let LH_QUOT_RECOVER = prove
 (`!k:num->A->bool i a r s. oc_sizes k /\ 0 < i /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ s IN lh_el k (lh_reltype k a)
    ==> (lh_quot k i a r = lh_quot k i a s <=> r = s) /\
        (~(r = s) ==> DISJOINT (lh_el k (lh_quot k i a r)) (lh_el k (lh_quot k i a s)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_EDGE_EXT) THEN
  FIRST_ASSUM STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `!t. lh_valid (k:num->A->bool) (lh_code k (lh_edges k a t)) /\
     lh_elts k (lh_code k (lh_edges k a t)) = lh_edges k a t /\
     lh_valid k (lh_pair k a (lh_code k (lh_edges k a t))) /\
     lh_valid k (lh_code k (lh_range_q k i a t))` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`a:A`;`t:A`] LH_QUOT_FIELDS) THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`a:A`;`t:A`] LH_QUOT_DATA) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[LH_STAGE_VALID; LH_DATA_FIELDS]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) a /\ ~(i = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_TYPE_VALID; LT_REFL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LH_QUOT; LH_TY; LH_TAG_EQ; ALL; LH_NAT_VALID; LH_TAG_VALID; CONS_11; LH_PAIR_EQ] THEN
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[LH_QUOT_LAWS; LH_RANGE_Q; DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[LH_CLASS_COMPARE]]);;

let LH_QUOT_ZERO = prove
 (`!k:num->A->bool a r. oc_sizes k /\ a IN lh_class k 0
    ==> lh_quot k 0 a r = a /\ (!x. lh_mk k 0 a r x = lh_star k)`,
  REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_QUOT; LH_PRP; LH_MK; LH_EL_POINTS;
                                     NOT_IN_EMPTY; IN_SING; EXISTS_REFL]);;

let LH_REVERSED = prove
 (`!k:num->A->bool i a r s x y. oc_sizes k /\ 0 < i /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ s IN lh_el k (lh_reltype k a) /\
    x IN lh_el k a /\ y IN lh_el k a /\ ~(x = y) /\
    (!u v. lh_edge k a r u v <=> u = x /\ v = y) /\
    (!u v. lh_edge k a s u v <=> u = y /\ v = x)
    ==> RSTC (lh_edge k a r) = RSTC (lh_edge k a s) /\
        lh_mk k i a r x = lh_mk k i a r y /\
        lh_mk k i a s x = lh_mk k i a s y /\
        ~(lh_quot k i a r = lh_quot k i a s) /\
        DISJOINT (lh_el k (lh_quot k i a r)) (lh_el k (lh_quot k i a s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(r:A = s)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_QUOT_RECOVER; LH_MK_EQ] THEN
  SUBGOAL_THEN `lh_edge (k:num->A->bool) a s = INV (lh_edge k a r)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; INV] THEN MESON_TAC[];
    REWRITE_TAC[RSTC_INV; FUN_EQ_THM; INV] THEN ASM_MESON_TAC[RSTC_SYM; RSTC_INC]]);;
