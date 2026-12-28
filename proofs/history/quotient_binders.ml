let LH_SUPPLIED_START = prove
 (`!k:num->A->bool w r d us a xs t.
    lh_supplied k w r d (lh_inst (lh_actuals us) a) xs t ==>
    lh_supplied k w r d (lh_sub lh_var (lh_inst (lh_actuals us) a)) xs t`,
  REWRITE_TAC[LH_SUB_ID]);;

let LH_Q_MK_DOMAIN = prove
 (`!k:num->A->bool w e r d u a rel x q t.
    let ev = lh_eval k w r d in
    oc_sizes k /\ lh_quot_scheme e lh_r_mk 1 t /\
    lh_supplied k w r d (lh_inst (lh_actuals [u]) t) [a;rel;x] q
    ==> ev a IN lh_class k (lh_leval r u) /\
        ev rel IN lh_el k (lh_reltype k (ev a)) /\ ev x IN lh_el k (ev a)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_QUOT_SCHEME;distinctness "lh_role"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_SUPPLIED_START) THEN
  ASM_REWRITE_TAC[LH_CLOSE;LH_BIND;LH_QPARAMS;APPEND;ITLIST;LH_ARR_TM;LH_SUPPLIED_BIND] THEN
  REWRITE_TAC[LH_CLOSE;LH_BIND;LH_QPARAMS;APPEND;ITLIST;LH_RESPECT;LH_QAT;LH_ARR_TM;LH_WEAKEN;
    LH_CALL;LH_APPS;LH_RENAME;LH_EVAL;LH_LEVAL;LH_PUSH;LH_RUP;MAP;o_THM;ADD_CLAUSES;
    num_CONV `1`;num_CONV `2`;num_CONV `3`;num_CONV `4`;num_CONV `5`;num_CONV `6`;LH_FROM_LIST;LENGTH;EL;HD;TL;LT] THEN
  ASM_SIMP_TAC[LH_EL_POINTS;GSYM LH_ARROW;GSYM LH_RELTYPE]);;

let LH_Q_IND_DOMAIN = prove
 (`!k:num->A->bool w e r d u a rel b h z q t.
    let ev = lh_eval k w r d and i = lh_leval r u in
    oc_sizes k /\ lh_quot_scheme e lh_r_qind 1 t /\
    lh_quotient_inputs k w e lh_r_qind (lh_from_list [i]) /\
    lh_supplied k w r d (lh_inst (lh_actuals [u]) t) [a;rel;b;h;z] q
    ==> ev b IN lh_el k (lh_arrow k (lh_quot k i (ev a) (ev rel)) (lh_sort k 0)) /\
        ev h IN lh_el k (lh_ind_method k i (ev a) (ev rel) (ev b))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_QUOT_SCHEME;LH_QUOTIENT_INPUTS;
    distinctness "lh_role";LH_FROM_LIST;LENGTH;EL;HD;LT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LH_SUPPLIED_START) THEN
  ASM_REWRITE_TAC[LH_CLOSE;LH_BIND;LH_QPARAMS;APPEND;ITLIST;LH_SUPPLIED_BIND] THEN
  REWRITE_TAC[LH_CLOSE;LH_BIND;LH_QPARAMS;APPEND;ITLIST;LH_RESPECT;LH_QAT;LH_ARR_TM;LH_WEAKEN;
    LH_CALL;LH_APPS;LH_RENAME;LH_EVAL;LH_LEVAL;LH_PUSH;LH_RUP;MAP;o_THM;ADD_CLAUSES;
    num_CONV `1`;num_CONV `2`;num_CONV `3`;num_CONV `4`;num_CONV `5`;num_CONV `6`;LH_FROM_LIST;LENGTH;EL;HD;TL;LT] THEN
  ASM_SIMP_TAC[LH_EL_POINTS;GSYM LH_ARROW;GSYM LH_RELTYPE] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> FIRST_ASSUM(fun s ->
    let inp = CONJ p (CONJ q s) in
    let mq = MATCH_MP LH_QUOT_AT inp and md = MATCH_MP LH_Q_METHOD_EVALUATED inp in
    RULE_ASSUM_TAC(REWRITE_RULE[mq;md])))) THEN ASM_REWRITE_TAC[]);;

let LH_Q_LIFT_DOMAIN = prove
 (`!k:num->A->bool w e r d u v a rel b l h z q t.
    let ev = lh_eval k w r d and i = lh_leval r u and j = lh_leval r v in
    oc_sizes k /\ lh_quot_scheme e lh_r_qlift 2 t /\
    lh_quotient_inputs k w e lh_r_qlift (lh_from_list [i;j]) /\
    lh_supplied k w r d (lh_inst (lh_actuals [u;v]) t) [a;rel;b;l;h;z] q
    ==> ev b IN lh_class k j /\ ev l IN lh_el k (lh_arrow k (ev a) (ev b)) /\
        ev h IN lh_el k (lh_respect_code k (ev a) (ev rel) (ev l))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_QUOT_SCHEME;distinctness "lh_role"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LH_SUPPLIED_START) THEN
  ASM_REWRITE_TAC[LH_CLOSE;LH_BIND;LH_QPARAMS;APPEND;ITLIST;LH_SUPPLIED_BIND] THEN
  REWRITE_TAC[LH_CLOSE;LH_BIND;LH_QPARAMS;APPEND;ITLIST;LH_RESPECT;LH_QAT;LH_ARR_TM;LH_WEAKEN;
    LH_CALL;LH_APPS;LH_RENAME;LH_EVAL;LH_LEVAL;LH_PUSH;LH_RUP;MAP;o_THM;ADD_CLAUSES;
    num_CONV `1`;num_CONV `2`;num_CONV `3`;num_CONV `4`;num_CONV `5`;num_CONV `6`;LH_FROM_LIST;LENGTH;EL;HD;TL;LT;LT_0;LT_SUC] THEN
  ASM_SIMP_TAC[LH_EL_POINTS;GSYM LH_ARROW;GSYM LH_RELTYPE] THEN STRIP_TAC THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `lh_from_list [lh_leval r u;lh_leval r v]`] @
    map (fun x -> mk_comb(`lh_eval (k:num->A->bool) w r d`,x))
        [`a:lh_term`;`b:lh_term`;`l:lh_term`;`rel:lh_term`] in
  MP_TAC(ISPECL args (REWRITE_RULE[LH_TWICE] LH_RESPECT_EVALUATED)) THEN
  ASM_REWRITE_TAC[LH_FROM_LIST;LENGTH;LT;LT_0;LT_SUC;num_CONV `1`;EL;HD;TL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;
