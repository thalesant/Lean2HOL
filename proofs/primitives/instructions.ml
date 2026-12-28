let LH_LINK_SUC = prove
 (`!k:num->A->bool w e en r d i t.
    lh_numbers k w e en /\ lh_link k w r d en i t
    ==> lh_link k w r d en (SUC i) (lh_apply (lh_sym e lh_r_s) t)`,
  REWRITE_TAC[LH_NUMBERS; LH_LINK; LH_EVAL; LH_EVAL_SYM] THEN SIMP_TAC[]);;

let LH_USES_OP = new_definition
 `lh_uses_op (k:num->A->bool) w e en op <=>
    !i j. lh_twice k (lh_val w e op) (en i) (en j) = en (lh_native op i j)`;;

let LH_LINK_OP = prove
 (`!k:num->A->bool w e r d en op i j a b.
    lh_uses_op k w e en op /\ lh_link k w r d en i a /\ lh_link k w r d en j b
    ==> lh_link k w r d en (lh_native op i j) (lh_binary e op a b)`,
  REWRITE_TAC[LH_USES_OP; LH_LINK; LH_EVAL_BINARY] THEN SIMP_TAC[]);;

let LH_LINK_VAR = prove
 (`!k:num->A->bool w r d rep:B->A v i.
    d i = rep v ==> lh_link k w r d rep v (lh_var i)`,
  REWRITE_TAC[LH_LINK; LH_EVAL]);;

let LH_LINK_NUM = prove
 (`!k:num->A->bool w e r d en n. lh_numbers k w e en
    ==> lh_link k w r d en n (lh_numeral n)`,
  SIMP_TAC[LH_NUMBERS; LH_LINK; LH_EVAL]);;

let LH_LINK_BOOL = prove
 (`!k:num->A->bool w e r d bt b. lh_booleans k w e bt
    ==> lh_link k w r d bt b (lh_truth e b)`,
  REWRITE_TAC[LH_BOOLEANS; LH_TRUTH; LH_LINK; LH_EVAL_SYM] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let LH_REP_N = prove
 (`!k:num->A->bool w e r d en. lh_numbers k w e en
   ==> lh_rep_at k w r d en (lh_sym e lh_r_nat)`,
  SIMP_TAC[LH_REP_AT; LH_EVAL_SYM; LH_NUMBERS]);;

let LH_REP_B = prove
 (`!k:num->A->bool w e r d bt. lh_booleans k w e bt
   ==> lh_rep_at k w r d bt (lh_sym e lh_r_bool)`,
  SIMP_TAC[LH_REP_AT; LH_EVAL_SYM; LH_BOOLEANS]);;

(* The implicit type in an application is read from the expected
   result encoding. Only arrows out of Nat are needed in these bodies. *)
let rec lh_body_type rep =
  if rep = `en:num->A` then `lh_sym e lh_r_nat`
  else if rep = `bt:bool->A` then `lh_sym e lh_r_bool`
  else mk_comb(`lh_arr_tm (lh_sym e lh_r_nat)`,lh_body_type(rand rep));;

let lh_link_app_tac (asl,g) =
  let rep = el 4 (snd(strip_comb g)) in
  (MATCH_MP_TAC LH_LINK_APP THEN
   MAP_EVERY EXISTS_TAC [`e:lh_item list`;`en:num->A`;lh_body_type rep]) (asl,g);;

let lh_link_tac =
  let push = map (fun i -> num_CONV(mk_small_numeral i)) (1--16) in
  REPEAT(FIRST [CONJ_TAC; GEN_TAC; CHANGED_TAC BETA_TAC;
    MATCH_MP_TAC LH_LINK_ITER THEN EXISTS_TAC `en:num->A`;
    MATCH_MP_TAC LH_LINK_LAM; MATCH_MP_TAC LH_LINK_OP;
    MATCH_MP_TAC LH_LINK_SUC; lh_link_app_tac;
    MATCH_MP_TAC LH_LINK_VAR THEN REWRITE_TAC(LH_PUSH::push);
    MATCH_MP_TAC LH_LINK_NUM THEN EXISTS_TAC `e:lh_item list`;
    MATCH_MP_TAC LH_LINK_BOOL;
    MATCH_MP_TAC LH_REP_ARR; MATCH_MP_TAC LH_REP_N; MATCH_MP_TAC LH_REP_B;
    FIRST_ASSUM ACCEPT_TAC]);;
