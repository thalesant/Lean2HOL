(* Optional regressions after proofs/replay.ml. No new constants or axioms. *)

(* Removing just the numerical Q1 conjunct preserves the complete check. *)

let () =
  print_thm LH_Q1_FROM_N3; print_newline();
  print_thm (prove
  (`!e sigs m r cap ps h fs us qs.
      lh_copy_guards e sigs m r cap ps h (lh_nested fs us qs) <=>
      (?n nr. MEM (lh_block n fs nr) e /\ lh_arguments n m r cap us) /\
      ALL (\f. let a = lh_special ps us qs f in
          lh_k52 sigs m r cap ps us qs f /\
          lh_n2 e m r cap ps (lh_indices a) /\ lh_n3 h a) fs`,
   REWRITE_TAC[LH_COPY_GUARDS; MESON[LH_Q1_FROM_N3]
     `!a h r. lh_n3 h a /\ lh_q1 r h a <=> lh_n3 h a`])); print_newline();;

let () = print_thm(prove
 (`lh_n2 [] 1 (\i:num. 0) 2 [] [] /\
    lh_q1 (\i:num. 0) lh_zero (lh_fam 10 [] [] (lh_param 0) []) /\
    ~lh_n3 lh_zero (lh_fam 10 [] [] (lh_param 0) [])`,
 REWRITE_TAC[LH_N2; APPEND; LH_EMPTY_CTX; LH_N3; LH_Q1; LH_HEIGHT; LH_LEQUIV; LH_LEVAL] THEN
 DISCH_THEN(MP_TAC o SPEC `\i:num. 1`) THEN CONV_TAC NUM_REDUCE_CONV)); print_newline();;

(* Keep u in the terms and in both signatures. Only the grant is
   numerical. This slice of the environment contains the records
   consulted by the two prefixes and the single-constructor lookup. *)
let audit_fields =
 let norm = lh_za_norm and app f xs = list_mk_comb(f,xs) in
 let u = `lh_param 0` and us = `[lh_param 0]` and f = `0` and c = `SUC 0` in
 let g = norm `[lh_assume (lh_sort_tm (lh_param 0)); lh_assume (lh_var 0)]` in
 let a = `lh_var (SUC 0)` and x = `lh_var 0` in
 let ctor = norm `lh_con 1 [lh_assume (lh_sort_tm (lh_param 0))] [lh_assume (lh_var 0)] [lh_var 0]` in
 let fam = norm (vsubst [ctor,`c:lh_ctor`]
   `lh_fam 0 [lh_assume (lh_sort_tm (lh_param 0))]
      [lh_assume (lh_var 0)] (lh_param 0) [c]`) in
 let env = rand(concl(REWRITE_CONV
     ([LH_HEADER; LH_CON_TYPE; LH_CON_TAIL; LH_PARS; LH_INDICES; LH_HEIGHT;
       LH_CLOSE; ITLIST; LH_BIND; LH_NAME; LH_FORMALS; LH_VARS; list_of_seq] @ lh_za_steps)
     (vsubst [fam,`s:lh_family`;ctor,`c:lh_ctor`]
       `[lh_sig 0 1 (lh_header s); lh_sig 1 1 (lh_con_type 1 s c);
         lh_block 1 [s] [0]; lh_checked 0 [0]; lh_checked 1 [0]]`))) in
 let p = app `lh_derives` [env;`SUC 0`;`\i:num. 0`;norm `4`] in
 let ctx,infer,_ = lh_za_get p in
 let z = norm `lh_call 1 [lh_param 0] [lh_var 1;lh_var 0]` in
 let b = norm `lh_call 0 [lh_param 0] [lh_var 2;lh_var 0]` in
 let t = app `lh_pi_tm` [a;b] and proj = app `lh_proj_tm` [f;`0`;z] in
 let res = norm (app `lh_plug` [proj;b]) in
 let pi h arg =
   let th = infer g h in
   let ty = rand(rand(concl th)) in
   let d,e = rand(rator ty),rand ty in
   [th; infer g arg; infer g d; infer (norm(app `lh_ext` [g;d])) e] in
 let cf = app `lh_const_tm` [c;us] and ff = app `lh_const_tm` [f;us] in
 let fx = app `lh_apply` [ff;a] in
 let deps = setify ([ctx g;infer g z;infer g (app `lh_apply` [cf;a]);
                    infer g (app `lh_apply` [fx;x])] @
                   pi cf a @ pi ff a @ pi fx x) in
 let support ths = mk_list(map (rand o concl) ths,`:lh_goal`) in
 let field i ty ths solve =
   prove(mk_comb(p,app `lh_field` [g;f;z;u;i;ty]),
    MATCH_MP_TAC LH_INTRO THEN EXISTS_TAC(support ths) THEN
    CONJ_TAC THENL [REWRITE_TAC(ALL::ths); ALL_TAC] THEN
    GEN_REWRITE_TAC I [LH_RULE] THEN DISJ2_TAC THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [g;f;z;u;i;ty] THEN REPEAT CONJ_TAC THENL
     [REFL_TAC; REWRITE_TAC[MEM]; lh_za_side; lh_za_side; lh_za_side;
      GEN_REWRITE_TAC I [LH_TRAVERSE] THEN solve]) in
 let rec spine ty = function
   | [] -> REWRITE_TAC[LH_SPINE; LH_HAS; MEM]
   | y::ys ->
       let d,e = rand(rator ty),rand ty in
       let level h v = rand(rand(rand(concl (infer h v)))) in
       GEN_REWRITE_TAC I [LH_SPINE] THEN MAP_EVERY EXISTS_TAC [d;e] THEN
       REPEAT CONJ_TAC THENL
        [REFL_TAC;
         REWRITE_TAC[LH_PI_PREM;LH_FORM;LH_TYPE_EQ] THEN CONJ_TAC THENL
           [EXISTS_TAC (level g d) THEN lh_za_side;
            EXISTS_TAC (level (norm(app `lh_ext` [g;d])) e) THEN lh_za_side];
         REWRITE_TAC[LH_HAS;MEM]; REWRITE_TAC[LH_HAS;MEM];
         REWRITE_TAC lh_za_steps THEN spine (norm(app `lh_plug` [y;e])) ys] in
 let prefix name args =
   let sg = lh_za_signature env name in
   let ty = norm (app `lh_inst` [mk_comb(`lh_actuals`,us);snd sg]) in
   GEN_REWRITE_TAC I [LH_PREFIX] THEN EXISTS_TAC ty THEN
   CONJ_TAC THENL [lh_za_decl sg; spine ty args] in
 let first = field `0` t deps
   (DISJ1_TAC THEN CONJ_TAC THENL [REFL_TAC; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [us;fam;ctor;`[lh_var (SUC 0)]`;`[lh_var 0]`;mk_comb(`lh_sort_tm`,u)] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[LH_SINGLE] THEN MAP_EVERY EXISTS_TAC [`SUC 0`; mk_list([fam],`:lh_family`);`[0]`] THEN
      REWRITE_TAC[LH_NAME;LH_CTORS] THEN lh_za_side;
      REWRITE_TAC[LH_PARS; LENGTH]; REWRITE_TAC[LH_INDICES; LENGTH];
      REWRITE_TAC(LH_HEIGHT::lh_za_steps);
      REWRITE_TAC(LH_HAS::MEM::lh_za_steps);
      REWRITE_TAC[LH_CNAME] THEN prefix c [a];
      REWRITE_TAC[APPEND] THEN prefix f [a;x]]) in
 let common = [ctx g;first;infer g a] in
 let legal = REWRITE_TAC[LH_LEGAL;LH_FORM;LH_TYPE_EQ;LH_HAS] THEN
   REPEAT CONJ_TAC THENL
    [EXISTS_TAC b THEN REWRITE_TAC[MEM]; EXISTS_TAC u THEN lh_za_side;
     DISCH_TAC THEN EXISTS_TAC u THEN lh_za_side] in
 let projection = prove(mk_comb(p,app `lh_eq` [g;proj;proj;a]),
    MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC(support common) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC(ALL::common); REWRITE_TAC[MEM]; lh_za_side;
      GEN_REWRITE_TAC I [LH_EQUATION] THEN DISJ2_TAC THEN DISJ1_TAC THEN
      REWRITE_TAC[LH_PROJECT] THEN MAP_EVERY EXISTS_TAC [f;`0`;z;z;u] THEN
      REPEAT CONJ_TAC THENL [REFL_TAC;REFL_TAC;legal;DISJ1_TAC THEN REFL_TAC]]) in
 let final = field `SUC 0` res (projection::common)
   (DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`0`;a;b] THEN
    REPEAT CONJ_TAC THENL [REFL_TAC; REWRITE_TAC[MEM]; DISJ2_TAC THEN
      REPEAT CONJ_TAC THENL [legal;REWRITE_TAC[LH_HAS;MEM];REWRITE_TAC lh_za_steps]]) in
 let want = norm (app `lh_call` [f;us;mk_list([a;proj],`:lh_term`)]) in
 if res <> want then failwith "Wrong index";
 [first; projection; final];;

(* Keep the submitted term as the delta. The earlier beta proof
   supplies the comparison independently of the primitive rule. *)
let audit_ordinary =
 let ty = `lh_za_add_ty` and body = `lh_add_term lh_za_ienv 3` in
 let wrap = vsubst [ty,`t:lh_term`; body,`b:lh_term`]
     `lh_apply (lh_lam_tm t (lh_var 0)) b` in
 let result = prove
  (vsubst [wrap,`x:lh_term`] `lh_ordinary_ok lh_za_ienv (\i:num. 0) 4 7 0 lh_za_add_ty
      (lh_open_def x)`,
  let env = REWRITE_CONV lh_za_env_rules `lh_za_ienv` in
  let check = lh_za_typed env (fun _ _ _ _ -> raise Not_found) in
  REWRITE_TAC[LH_ORDINARY_OK; LH_BODY_OK; LH_HAS] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC ([LH_FRESH; PAIRWISE] @ lh_za_env_rules) THEN
    REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NOT_SUC; SUC_INJ];
    MESON_TAC[LH_ZA_ADD_CHECK;LH_ORDINARY_OK];
    REWRITE_TAC ([LH_ZA_ADD_TY; LH_ARR_TM; LH_ADD_TERM; LH_ITER_TM; LH_SYM; LH_ZA_ROLES]
               @ lh_za_steps) THEN check]) in
 result;;

let audit_variant =
 let ty = `lh_za_add_ty` and body = `lh_add_term lh_za_ienv 3` in
 let wrap = vsubst [ty,`t:lh_term`; body,`b:lh_term`]
     `lh_apply (lh_lam_tm t (lh_var 0)) b` in
 let typeref = `lh_sort_tm (lh_succ lh_zero)` in
 let p = `lh_derives lh_za_ienv 0 (\i:num. 0) 4` and g = `[]:lh_entry list` in
 let tctx = `[lh_assume lh_za_add_ty]` in
 let eq g x y a = list_mk_comb(`lh_eq`,[g;x;y;a]) in
 let z = eq g wrap body ty in
 let dom = eq g ty ty typeref and cod = eq tctx ty ty typeref and
     v = eq tctx `lh_var 0` `lh_var 0` ty and arg = eq g body body ty in
 let ctx = `lh_ctx []` in
 let rules = [LH_ZA_ADD_TY; LH_ARR_TM; LH_ADD_TERM; LH_ITER_TM; LH_SYM; LH_ZA_ROLES]
               @ lh_za_steps in
 let env = REWRITE_CONV lh_za_env_rules `lh_za_ienv` in
 let check = lh_za_typed env (fun _ _ _ _ -> raise Not_found) in
 let prem = map (fun a -> prove(mk_comb(p,a),REWRITE_TAC rules THEN check)) [dom;cod;v;arg] in
 let dep = mk_list([ctx;dom;cod;v;arg],`:lh_goal`) in
 let step = (GEN_REWRITE_TAC I [LH_PRINCIPAL] THEN DISJ1_TAC THEN
              GEN_REWRITE_TAC I [LH_UNFOLD] THEN DISJ2_TAC THEN DISJ1_TAC THEN
              MAP_EVERY EXISTS_TAC [ty;`lh_var 0`;body;ty] THEN CONJ_TAC THENL
               [REWRITE_TAC[LH_PI_PREM; LH_FORM; LH_TYPE_EQ; LH_EXT; APPEND] THEN
                CONJ_TAC THEN EXISTS_TAC `lh_succ lh_zero` THEN
                REWRITE_TAC[MEM; LH_LEVAL] THEN CONV_TAC NUM_REDUCE_CONV;
                REWRITE_TAC([LH_HAS; LH_EXT; APPEND; MEM] @ rules)]) in
 let eqn = prove(mk_comb(p,z),MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC dep THEN
   REPEAT CONJ_TAC THENL [REWRITE_TAC([ALL; LH_EMPTY_CTX] @ prem); REWRITE_TAC[MEM];
    REWRITE_TAC rules THEN lh_za_side; GEN_REWRITE_TAC I [LH_EQUATION] THEN
    REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN step]) in

 let wh = prove(mk_comb(p,list_mk_comb(`lh_wh`,[g;wrap;body;ty])),
    MATCH_MP_TAC LH_INTRO THEN EXISTS_TAC (mk_list([z;ctx;dom;cod;v;arg],`:lh_goal`)) THEN
    CONJ_TAC THENL [REWRITE_TAC([ALL; LH_EMPTY_CTX;eqn] @ prem); ALL_TAC] THEN
    GEN_REWRITE_TAC I [LH_RULE] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [g;wrap;body;ty] THEN REPEAT CONJ_TAC THENL
    [REWRITE_TAC[MEM];REWRITE_TAC rules THEN lh_za_side;
     DISJ2_TAC THEN CONJ_TAC THENL [REFL_TAC; GEN_REWRITE_TAC I [LH_DIRECTED] THEN
       CONJ_TAC THENL [REWRITE_TAC[MEM]; DISJ1_TAC THEN step]]]) in
 let cat = prove(vsubst [wrap,`x:lh_term`] `lh_catalog lh_za_ienv lh_r_add 7 x`,
    REWRITE_TAC[LH_CATALOG; LH_OPS; MEM; LH_ZA_ROLES; LH_COMPARE; distinctness "lh_role";
      LH_BODY_DEPS; LH_PRESENT; ALL] THEN DISJ1_TAC THEN EXISTS_TAC `3` THEN
    CONJ_TAC THENL
     [REWRITE_TAC (LH_NAT_PEER::lh_za_env_rules) THEN
      MAP_EVERY EXISTS_TAC [`lh_nat_view 0 (SUC 0) (SUC (SUC 0))`;
       `[lh_row_body [lh_param 0] [lh_nat_view 0 (SUC 0) (SUC (SUC 0))] [SUC (SUC (SUC 0))] 0;
         lh_row_body [lh_param 0] [lh_nat_view 0 (SUC 0) (SUC (SUC 0))] [SUC (SUC (SUC 0))] (SUC 0)]`] THEN
      REWRITE_TAC lh_za_ir;
      DISJ2_TAC THEN GEN_TAC THEN MAP_EVERY EXISTS_TAC [`4`;ty] THEN
      REWRITE_TAC[LH_BODY_TM] THEN
      MP_TAC(SPECL [`0`;`\i:num. 0`;`r:num->num`] LH_BELOW_DERIVES) THEN
      REWRITE_TAC[LH_AGREE_BELOW;LT] THEN DISCH_THEN MATCH_MP_TAC THEN ACCEPT_TAC eqn]) in
 let node = vsubst [wrap,`x:lh_term`]
   `(lh_builtin lh_r_add 7 0 lh_za_add_ty (lh_open_def x),
     [lh_sig 7 0 lh_za_add_ty;lh_roleof lh_r_add 7;lh_delta 7 0 x],[(\i:num. 0)])` in
 let step = prove(mk_comb(`lh_wr_step lh_catalog 4 lh_za_ienv`,node),
   REWRITE_TAC[LH_WR_STEP; FST; SND; NOT_CONS_NIL; ALL; LH_WR_TRANSACTION;
                audit_ordinary; LH_ZA_ROLES; LH_PUBLIC_BODY] THEN
   CONJ_TAC THENL
    [REWRITE_TAC[LH_PRIM_SCHEME] THEN DISJ2_TAC THEN
     REWRITE_TAC[LH_OPS; MEM; LH_COMPARE; distinctness "lh_role"; LH_SYM;
       LH_ZA_ADD_TY; LH_ZA_ROLES];
     DISJ2_TAC THEN EXISTS_TAC wrap THEN REWRITE_TAC[cat; LH_OPS; MEM]]) in
 let history = prove(vsubst [node,`z:lh_tx#lh_item list#(num->num)list`]
   `lh_wr_history lh_catalog 4 [] (APPEND lh_za_nodes (APPEND lh_za_inodes [z]))`,
   REWRITE_TAC[LH_ZA_JOIN; CONJUNCT1 LH_ZA_NHISTORY; GSYM LH_ZA_NENV;
      CONJUNCT1 LH_ZA_IHISTORY; GSYM LH_ZA_IENV; LH_WR_HISTORY; step]) in
 let k = `k:num->A->bool` and raw = `raw:lh_symbol->A` and l = rand(concl history) in
 let tests = prove(vsubst [l,`l:(lh_tx#lh_item list#(num->num)list)list`]
   `!k:num->A->bool raw. lh_wr_tests k raw l`,
   REPEAT GEN_TAC THEN REWRITE_TAC[GSYM(MATCH_MP LH_WR_POSTULATES history)] THEN
   REWRITE_TAC[LH_ZA_NODES; LH_ZA_INODES; MAP; APPEND; LH_AX; LH_WR_POST;
               LH_RAW_TEST; FST; LH_ZA_NTX; LH_ZA_ITX; distinctness "lh_tx"]) in
 let size = `oc_sizes (k:num->A->bool)` in
 let sound = GENL [k;raw] (DISCH size (CONJUNCT1
   (MATCH_MP (ISPECL [k;raw;`4`;l] LH_FULL_HISTORY)
     (CONJ (ASSUME size) (CONJ history (ISPECL [k;raw] tests)))))) in
 [eqn;wh;cat;step;history;tests;sound];;

(* Text functions cannot acquire both a transparent body and a role. *)

let () = print_thm (prove
 (`!cat e r cap c n a t out. ~lh_submitted_tx cat e r cap
    (lh_builtin lh_r_ofnat c n a (lh_open_def t)) out`,
  REWRITE_TAC[LH_WR_TRANSACTION; distinctness "lh_body"; LH_OPS; MEM;
           distinctness "lh_role"])); print_newline();;

let () = print_thm (prove
 (`!e ks cs out. lh_designate e ks cs out ==> ~MEM lh_r_ofnat ks /\ ~MEM lh_r_add ks`,
  REWRITE_TAC[LH_DESIGNATE; LH_BASE_DATA; LH_NAT_ROLES; LH_BOOL_ROLES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[MEM; distinctness "lh_role"])); print_newline();;

let () =
  List.iter (fun th -> if hyp th <> [] || frees (concl th) <> []
                       then failwith "Open audit result")
    (audit_fields @ audit_variant @ [audit_ordinary;LH_NUMERAL_EXT;LH_REJECT_ADD]);
  lh_check_stock ();
  print_endline "PASS source audit | Q1, indexed projection, designated beta variant";;
