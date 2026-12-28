(* The statement, the two motives and the proof are separate terms.
   4 is identity, 5 reflexivity, 6 identity elimination, 7 addition. *)
let LH_ZA_EQ = new_definition
 `lh_za_eq x y = lh_call 4 [lh_succ lh_zero] [lh_const_tm 0 [];x;y]`;;

let LH_ZA_REFL = new_definition
 `lh_za_refl x = lh_call 5 [lh_succ lh_zero] [lh_const_tm 0 [];x]`;;

let LH_ZA_SUCC = new_definition
 `lh_za_succ x = lh_apply (lh_const_tm 2 []) x`;;

let LH_ZA_SUM = new_definition
 `lh_za_sum x = lh_call 7 [] [lh_const_tm 1 [];x]`;;

let LH_ZA_PROP = new_definition
 `lh_za_prop = lh_pi_tm (lh_const_tm 0 []) (lh_za_eq (lh_za_sum (lh_var 0)) (lh_var 0))`;;

let LH_ZA_MOTIVE = new_definition
 `lh_za_motive = lh_lam_tm (lh_const_tm 0 [])
                  (lh_za_eq (lh_za_sum (lh_var 0)) (lh_var 0))`;;

let LH_ZA_CONGR = new_definition
 `lh_za_congr x y h =
    let motive = lh_lam_tm (lh_const_tm 0 [])
      (lh_lam_tm (lh_za_eq (lh_weaken 1 x) (lh_var 0))
        (lh_za_eq (lh_za_succ (lh_weaken 2 x)) (lh_za_succ (lh_var 1)))) in
    lh_call 6 [lh_succ lh_zero]
       [lh_const_tm 0 []; x; motive; lh_za_refl (lh_za_succ x); y; h]`;;

let LH_ZA_STEP = new_definition
 `lh_za_step = lh_lam_tm (lh_const_tm 0 [])
    (lh_lam_tm (lh_za_eq (lh_za_sum (lh_var 0)) (lh_var 0))
       (lh_za_congr (lh_za_sum (lh_var 1)) (lh_var 1) (lh_var 0)))`;;

let LH_ZA_PROOF = new_definition
 `lh_za_proof = lh_call 3 [lh_zero]
     [lh_za_motive; lh_za_refl (lh_const_tm 1 []); lh_za_step]`;;

let lh_za_terms =
  [LH_ZA_PROOF; LH_ZA_STEP; LH_ZA_CONGR; LH_ZA_MOTIVE; LH_ZA_PROP;
   LH_ZA_SUM; LH_ZA_SUCC; LH_ZA_REFL; LH_ZA_EQ; LET_DEF; LET_END_DEF] @ lh_za_steps;;

(* The only arithmetic reductions allowed by this generator are the
   source equations for a zero or successor in the second argument. *)
let lh_za_arithmetic infer equation g x =
  let app a b = list_mk_comb(`lh_apply`,[a;b]) in
  let z = lh_za_norm `lh_const_tm 1 []` and s = lh_za_norm `lh_const_tm 2 []` in
  let plus = app (lh_za_norm `lh_const_tm 7 []`) z in
  if rator x <> mk_comb(`lh_apply`,plus) then raise Not_found;
  let b = rand x in
  let y,deps,finish =
    if b = z then z,[],REWRITE_TAC[LH_ZERO_PAT;LH_SYM;LH_ZA_NAMES] THEN lh_za_side
    else if is_comb b && rator b = mk_comb(`lh_apply`,s) then
      let v = rand b in
      app s (app plus v),[infer g v],
      (DISJ2_TAC THEN EXISTS_TAC v THEN
       REWRITE_TAC[LH_SUC_PAT;LH_SYM;LH_ZA_NAMES;LH_HAS;LH_BINARY;
          distinctness "lh_role"] THEN lh_za_side)
    else raise Not_found in
  let ty = `lh_const_tm 0 []` in
  equation g x y ty (infer g x::infer g y::infer g z::infer g b::deps)
    (REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN
     GEN_REWRITE_TAC I [LH_PRINCIPAL] THEN REPLICATE_TAC 3 DISJ2_TAC THEN
     REPEAT CONJ_TAC THENL
      [REWRITE_TAC[LH_HAS] THEN lh_za_side; REWRITE_TAC[LH_HAS] THEN lh_za_side;
       DISJ2_TAC THEN DISJ1_TAC THEN GEN_REWRITE_TAC I [LH_NUMERIC] THEN
       MAP_EVERY EXISTS_TAC [`lh_r_add`;z;b] THEN
       REWRITE_TAC[LH_OPS; MEM; LH_ZA_NAMES; LH_COMPARE; LH_BINARY; LH_SYM;
                   LH_HAS; distinctness "lh_role"] THEN
       REPEAT CONJ_TAC THEN TRY lh_za_side THEN DISJ1_TAC THEN
       GEN_REWRITE_TAC I [LH_OPEN_EQ] THEN
       (if b = z then DISJ1_TAC else DISJ2_TAC) THEN finish]);;

let lh_za_source_type =
  let env = REWRITE_CONV lh_za_final `lh_za_env` in
  let check = lh_za_compiler (lh_za_norm `lh_derives lh_za_env 0 (\i:num. 0) 4`) env lh_za_arithmetic in
  fun (_,w as gl) -> match snd(strip_comb(rand w)) with
    | [g;x;y;t] when x = y -> ACCEPT_TAC (check g x t) gl
    | _ -> failwith "Expected a source typing";;

let LH_ZA_FORMATION = prove
 (`lh_has (lh_derives lh_za_env 0 (\i:num. 0) 4) [] lh_za_prop (lh_sort_tm lh_zero)`,
  REWRITE_TAC (LH_HAS::lh_za_terms) THEN lh_za_source_type);;

let LH_ZA_BASE = prove
 (`lh_has (lh_derives lh_za_env 0 (\i:num. 0) 4) [] (lh_za_refl (lh_const_tm 1 []))
     (lh_apply lh_za_motive (lh_const_tm 1 []))`,
  REWRITE_TAC (LH_HAS::lh_za_terms) THEN lh_za_source_type);;

let LH_ZA_INDUCTION_STEP = prove
 (`lh_has (lh_derives lh_za_env 0 (\i:num. 0) 4) [] lh_za_step
     (lh_pi_tm (lh_const_tm 0 [])
       (lh_pi_tm (lh_apply lh_za_motive (lh_var 0))
         (lh_apply lh_za_motive (lh_za_succ (lh_var 1)))))`,
  REWRITE_TAC (LH_HAS::lh_za_terms) THEN lh_za_source_type);;

let LH_ZA_DERIVATION = prove
 (`lh_has (lh_derives lh_za_env 0 (\i:num. 0) 4) [] lh_za_proof lh_za_prop`,
  REWRITE_TAC (LH_HAS::lh_za_terms) THEN lh_za_source_type);;

let LH_ZERO_ADD_SOURCE = prove
 (`lh_wr_history lh_catalog 4 [] lh_za_history /\
    lh_has (lh_derives (lh_wr_run [] lh_za_history) 0 (\i:num. 0) 4)
       [] lh_za_prop (lh_sort_tm lh_zero) /\
    lh_has (lh_derives (lh_wr_run [] lh_za_history) 0 (\i:num. 0) 4)
       [] lh_za_proof lh_za_prop`,
  REWRITE_TAC[GSYM LH_ZA_ENV; CONJUNCT1 LH_ZA_ADMITTED; LH_ZA_FORMATION;
              LH_ZA_DERIVATION]);;
