let LH_RESPECT_CODE = new_definition
 `lh_respect_code (k:num->A->bool) a r f =
    lh_pi k a (\x. lh_pi k a (\y. lh_arrow k (lh_twice k r x y)
       (lh_prp k (lh_app k f x = lh_app k f y))))`;;

let LH_RESPECT_TRUE = prove
 (`!k:num->A->bool i a r f. oc_sizes k /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a)
    ==> lh_respect_code k a r f =
        lh_prp k (!x y. lh_edge k a r x y ==> lh_app k f x = lh_app k f y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP LH_REL_APP th) THEN STRIP_ASSUME_TAC th) THEN
  SUBGOAL_THEN `lh_respect_code (k:num->A->bool) a r f =
    lh_pi k a (\x. lh_pi k a (\y. lh_prp k (lh_star k IN lh_el k (lh_twice k r x y)
                                 ==> lh_app k f x = lh_app k f y)))` SUBST1_TAC THENL
   [REWRITE_TAC[LH_RESPECT_CODE] THEN MATCH_MP_TAC LH_PI_CONG THEN REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_PI_CONG THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LH_IMPLIES_CODE];
    ASM_SIMP_TAC[LH_ALL_CODE; LH_EDGE] THEN AP_TERM_TAC THEN MESON_TAC[]]);;

let LH_REP_Q = new_definition
 `lh_rep_q (k:num->A->bool) i a r z = @x. x IN lh_el k a /\ z = lh_mk k i a r x`;;

let LH_REPRESENTED = prove
 (`!k:num->A->bool i a r z. oc_sizes k /\ a IN lh_class k i /\
    z IN lh_el k (lh_quot k i a r) ==> lh_rep_q k i a r z IN lh_el k a /\
       z = lh_mk k i a r (lh_rep_q k i a r z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_REP_Q] THEN
  CONV_TAC SELECT_CONV THEN UNDISCH_TAC `z IN lh_el (k:num->A->bool) (lh_quot k i a r)` THEN
  ASM_SIMP_TAC[LH_QUOT_LAWS; LH_RANGE_Q; IN_IMAGE] THEN MESON_TAC[]);;

let LH_LIFT_COMPUTE = prove
 (`!k:num->A->bool i a r f h. oc_sizes k /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ h IN lh_el k (lh_respect_code k a r f)
    ==> !x. x IN lh_el k a ==>
      lh_app k f (lh_rep_q k i a r (lh_mk k i a r x)) = lh_app k f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x y. RSTC (lh_edge (k:num->A->bool) a r) x y
     ==> lh_app k f x = lh_app k f y` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`a:A`;`r:A`;`f:A`] LH_RESPECT_TRUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `h IN lh_el (k:num->A->bool) (lh_respect_code k a r f)` THEN
    ASM_SIMP_TAC[LH_PRP_LAWS] THEN STRIP_TAC THEN
    MATCH_MP_TAC RSTC_INDUCT THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`a:A`;`r:A`;`lh_mk (k:num->A->bool) i a r x`]
    LH_REPRESENTED) THEN ASM_SIMP_TAC[LH_MK_IN] THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LH_MK_EQ]);;

let LH_IND_METHOD = new_definition
 `lh_ind_method (k:num->A->bool) i a r p =
    lh_pi k a (\x. lh_app k p (lh_mk k i a r x))`;;

let LH_IND_COMPUTE = prove
 (`!k:num->A->bool i a r p g. oc_sizes k /\ a IN lh_class k i /\
    p IN lh_el k (lh_arrow k (lh_quot k i a r) (lh_sort k 0)) /\
    g IN lh_el k (lh_ind_method k i a r p)
    ==> (!z. z IN lh_el k (lh_quot k i a r) ==> lh_star k IN lh_el k (lh_app k p z)) /\
        (!x. x IN lh_el k a ==> lh_star k = lh_app k g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. z IN lh_el (k:num->A->bool) (lh_quot k i a r) ==>
      lh_app k p z IN lh_class k 0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`SUC 0`;`lh_quot (k:num->A->bool) i a r`;
      `lh_sort (k:num->A->bool) 0`;`p:A`;`z:A`] LH_ARROW_OUT) THEN
    ASM_SIMP_TAC[LH_EL_POINTS; LH_SORT_CLASS; LH_QUOT_LAWS]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN lh_el (k:num->A->bool) a ==>
     lh_app k g x IN lh_el k (lh_app k p (lh_mk k i a r x))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`0`;`a:A`;
      `\x:A. lh_app (k:num->A->bool) p (lh_mk k i a r x)`;`g:A`] LH_ETA) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_IND_METHOD]) THEN
    ASM_SIMP_TAC[LH_TYPED; LH_MK_IN; LH_SECTION]; ALL_TAC] THEN
  MATCH_MP_TAC (TAUT `(q /\ (q ==> p)) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_PROOF_IS_STAR; LH_MK_IN];
    ASM_SIMP_TAC[LH_QUOT_LAWS; LH_RANGE_Q; IN_IMAGE] THEN ASM_MESON_TAC[]]);;
