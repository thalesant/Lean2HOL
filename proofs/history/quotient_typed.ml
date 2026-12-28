let LH_QUOTIENT_OPERATION = new_definition
 `lh_quotient_operation (k:num->A->bool) op r =
    if op = lh_r_quot then lh_quot_value k (r 0)
    else if op = lh_r_mk then lh_mk_value k (r 0)
    else if op = lh_r_qind then lh_qind_value k (r 0)
    else lh_qlift_value k (r 0) (r 1)`;;

let LH_QUOTIENT_TYPED = prove
 (`!k:num->A->bool w e op n a r u.
    oc_sizes k /\ lh_quotient_inputs k w e op r /\ lh_quot_scheme e op n a
    ==> lh_quotient_operation k op r IN lh_el k (lh_eval k w r u a)`,
  let compare_type full levels (asl,goal) =
    let law = MATCH_MP (ISPECL (`k:num->A->bool`::levels) full) (ASSUME `oc_sizes (k:num->A->bool)`) in
    let mem = REWRITE_RULE[GSYM LH_ARROW] (el 1 (CONJUNCTS (REWRITE_RULE[LH_DELIVERS] law))) in
    let typ tm = rand(rand tm) in
    (SUBGOAL_THEN (mk_eq(typ goal,typ(concl mem))) SUBST1_TAC THENL
      [ALL_TAC; ACCEPT_TAC mem]) (asl,goal) in
  let binder = MATCH_MP_TAC LH_PI_CONG THEN REWRITE_TAC[] THEN GEN_TAC THEN
    BETA_TAC THEN ASM_SIMP_TAC[LH_EL_POINTS] THEN DISCH_TAC in
  let levels = [`(r:num->num) 0`] in
  REWRITE_TAC[LH_QUOT_SCHEME] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `op:lh_role`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_QUOTIENT_INPUTS]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[distinctness "lh_role"]) THEN
  ASM_REWRITE_TAC[LH_QUOTIENT_OPERATION;distinctness "lh_role"] THEN
  REWRITE_TAC[LH_CLOSE;LH_BIND;LH_QPARAMS;APPEND;ITLIST;LH_RESPECT;LH_QAT;LH_ARR_TM;LH_WEAKEN;
    LH_CALL;LH_APPS;LH_RENAME;LH_EVAL;LH_LEVAL;LH_PUSH;LH_RUP;MAP;o_THM;ADD_CLAUSES;
    num_CONV `1`;num_CONV `2`;num_CONV `3`;num_CONV `4`;num_CONV `5`;num_CONV `6`] THEN
  REWRITE_TAC[GSYM (num_CONV `1`);GSYM LH_ARROW;GSYM LH_RELTYPE] THEN
  ASM_REWRITE_TAC[] THENL
   [compare_type LH_QUOT_VALUE_FULL levels THEN REFL_TAC;
    compare_type LH_MK_VALUE_FULL levels THEN binder THEN binder THEN ASM_SIMP_TAC[LH_QUOT_AT];
    compare_type LH_QLIFT_VALUE_FULL (levels @ [`(r:num->num) 1`]) THEN
    binder THEN binder THEN binder THEN binder THEN
    ASM_SIMP_TAC[LH_QUOT_AT;REWRITE_RULE[LH_TWICE] LH_RESPECT_EVALUATED];
    compare_type LH_QIND_VALUE_FULL levels THEN binder THEN binder THEN
    ASM_SIMP_TAC[LH_QUOT_AT; LH_Q_METHOD_EVALUATED]]);;
