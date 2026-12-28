let LH_NAT_FAMILY = new_definition
 `lh_nat_family a z s = lh_fam a [] [] (lh_succ lh_zero)
    [lh_con z [] [] [];lh_con s [] [lh_assume (lh_const_tm a [])] []]`;;

let LH_NAT_VIEW = new_definition
 `lh_nat_view a z s = lh_component (lh_nat_family a z s) [] [] (lh_nat_family a z s)
    [[];[lh_child 0 [] []]]`;;

let lh_nat_rules =
 [LH_NAT_VIEW; LH_NAT_FAMILY; LH_IH; LH_TARGET; LH_INPUTS; LH_CHILD_ARGS;
  LH_CHILD_BODY; LH_ANSWER_BODY; LH_RECUR_CALL; LH_ABSTRACT; LH_PCOUNT;
  LH_RECUR_ARGS; LH_ROW_ARGS; LH_OPEN_MANY; LH_FEED; LH_ACTUALS;
  distinctness "lh_shape"; ITER] @ lh_two_generated;;

let LH_NAT_METHOD_CLOSURE = prove
 (`!k:num->A->bool a en rc b z m.
    let R = lh_app k (lh_twice k rc (lh_const k a b) z) m in
    oc_sizes k /\ a IN lh_class k 1 /\ lh_coords (lh_el k a) en /\
    b IN lh_class k 1 /\ z IN lh_el k b /\ m IN lh_el k (lh_arrow k a (lh_arrow k b b)) /\
    lh_app k R (en 0) = z /\
    (!i. lh_app k R (en (SUC i)) = lh_twice k m (en i) (lh_app k R (en i)))
    ==> !i. lh_app k R (en i) IN lh_el k b`,
  REWRITE_TAC[LET_DEF;LET_END_DEF; LH_COORDS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV) [LH_TWICE] THEN
  MATCH_MP_TAC LH_ARROW_OUT THEN MAP_EVERY EXISTS_TAC [`1`;`1`;`b:A`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_ARROW_OUT THEN
  MAP_EVERY EXISTS_TAC [`1`;`lh_imax 1 1`;`a:A`] THEN ASM_SIMP_TAC[LH_ARROW_FORM]);;

let LH_NAT_METHOD_WALK = prove
 (`!k:num->A->bool w rho a z s b base mth n.
    let D = w (lh_global a []) [] in
    oc_sizes k /\ rho 0 = 1 /\ D IN lh_class k 1 /\
    w (lh_global z []) [] IN lh_el k D /\
    (!x. x IN lh_el k D ==> lh_app k (w (lh_global s []) []) x IN lh_el k D) /\
    b IN lh_class k 1 /\ base IN lh_el k b /\
    mth IN lh_el k (lh_arrow k D (lh_arrow k b b)) /\
    n IN lh_el k D
    ==> ?d. lh_walk_fields k w rho (\j. lh_star k)
      (lh_peer_tel [] [lh_nat_view a z s] (lh_param 0) 0)
      [lh_const k D b; base; mth; n] d`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let dom = `(w:lh_symbol->A list->A) (lh_global a []) []` in
  MP_TAC(ISPECL [`k:num->A->bool`;`1`;`1`;dom;`b:A`] LH_CONST_SORT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC ([LH_WALK_STEP; CONJUNCT1 LH_WALK_FIELDS; NOT_CONS_NIL;
    LH_EVAL;LH_LEVAL; EXISTS_REFL] @ lh_nat_rules) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_ARROW]) THEN ASM_SIMP_TAC[GSYM (num_CONV `1`)] THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC (MATCH_MP (SET_RULE `(x:A) IN s ==> t = s ==> x IN t`) th)) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC LH_PI_CONG THEN ASM_SIMP_TAC[]);;

let LH_NAT_ZERO_CALL = prove
 (`!k:num->A->bool w e r d a z s c rows b t.
    let R = lh_app k (lh_twice k (w (lh_global c [1]) []) (d 0) (d 1)) (d 2) in
    lh_installed_peers k w e 0 r 2 /\
    MEM (lh_group 1 (lh_param 0) [lh_nat_view a z s] [c] rows) e /\ LENGTH rows = 2 /\
    lh_supplied_prefix k w e 0 r 2 d z [] [] b /\
    lh_supplied_prefix k w e 0 r 2 d c [lh_succ lh_zero]
      [lh_var 0;lh_var 1;lh_var 2;(lh_const_tm z [])] t /\
    (w (lh_global z []) []) IN lh_el k (w (lh_global a []) [])
    ==> lh_app k R (w (lh_global z []) []) = d 1`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`0`;`r:num->num`;
    `2`;`d:num->A`;`1`;`lh_param 0`;`[lh_nat_view a z s]`;`[c:num]`;`rows:lh_term list`;`0`;
    `[lh_succ lh_zero]`;`[]:lh_term list`;`[lh_var 0;lh_var 1;lh_var 2]`;`[]:lh_term list`;
    `0`;`0`;`lh_nat_view a z s`;`lh_con z [] [] []`;`lh_actuals [lh_succ lh_zero]`;
    `[]:lh_level list`;`[]:lh_term list`;`[]:lh_term list`;`(lh_const_tm z [])`;`lh_const_tm a []`;
    `[]:lh_term list`;`b:lh_term`;`t:lh_term`;`[lh_var 0;lh_var 1;lh_var 2;(lh_const_tm z [])]`]
    LH_SUPPLIED_COMPUTATION) THEN
  REWRITE_TAC([LH_TWICE;LH_PEER_AT;LH_ARGUMENTS;LH_ROW_AT;LH_LSCOPE;LH_LEVAL;
     LH_EVAL;LH_RUN_ARGS;LE_SUC;LE_0;LH_LVARS;NOT_IN_EMPTY] @ lh_nat_rules) THEN
  DISCH_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let LH_NAT_SUCCESSOR_CALL = prove
 (`!k:num->A->bool w e r d a z s c rows b t.
    let R = lh_app k (lh_twice k (w (lh_global c [1]) []) (d 0) (d 1)) (d 2) in
    lh_installed_peers k w e 0 r 2 /\
    MEM (lh_group 1 (lh_param 0) [lh_nat_view a z s] [c] rows) e /\ LENGTH rows = 2 /\
    lh_supplied_prefix k w e 0 r 2 d s [] [lh_var 3] b /\
    lh_supplied_prefix k w e 0 r 2 d c [lh_succ lh_zero]
      [lh_var 0;lh_var 1;lh_var 2;(lh_apply (lh_const_tm s []) (lh_var 3))] t /\
    (lh_app k (w (lh_global s []) []) (d 3)) IN lh_el k (w (lh_global a []) [])
    ==> lh_app k R (lh_app k (w (lh_global s []) []) (d 3)) = lh_twice k (d 2) (d 3) (lh_app k R (d 3))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`0`;`r:num->num`;
    `2`;`d:num->A`;`1`;`lh_param 0`;`[lh_nat_view a z s]`;`[c:num]`;`rows:lh_term list`;`0`;
    `[lh_succ lh_zero]`;`[]:lh_term list`;`[lh_var 0;lh_var 1;lh_var 2]`;`[]:lh_term list`;
    `1`;`1`;`lh_nat_view a z s`;`lh_con s [] [lh_assume (lh_const_tm a [])] []`;`lh_actuals [lh_succ lh_zero]`;
    `[]:lh_level list`;`[]:lh_term list`;`[lh_var 3]:lh_term list`;`(lh_apply (lh_const_tm s []) (lh_var 3))`;`lh_const_tm a []`;
    `[lh_var 3]:lh_term list`;`b:lh_term`;`t:lh_term`;`[lh_var 0;lh_var 1;lh_var 2;(lh_apply (lh_const_tm s []) (lh_var 3))]`]
    LH_SUPPLIED_COMPUTATION) THEN
  REWRITE_TAC([LH_TWICE;LH_PEER_AT;LH_ARGUMENTS;LH_ROW_AT;LH_LSCOPE;LH_LEVAL;
     LH_EVAL;LH_RUN_ARGS;LE_SUC;LE_0;LH_LVARS;NOT_IN_EMPTY] @ lh_nat_rules) THEN
  DISCH_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
