let LH_MK = new_definition
 `lh_mk (k:num->A->bool) i a r x =
    if i = 0 then lh_star k else
    lh_qclass k i a (lh_code k (lh_edges k a r)) (lh_code k (lh_orbit k a r x))`;;

let LH_RANGE_Q = new_definition
 `lh_range_q (k:num->A->bool) i a r = IMAGE (lh_mk k i a r) (lh_el k a)`;;

let LH_QUOT = new_definition
 `lh_quot (k:num->A->bool) i a r =
    if i = 0 then lh_prp k (?x. x IN lh_el k a) else
    lh_ty k i (lh_tag k 10 []) (lh_pair k a (lh_code k (lh_edges k a r)))
              (lh_code k (lh_range_q k i a r))`;;

let LH_QUOT_FIELDS = prove
 (`!k:num->A->bool i a r. oc_sizes k /\ 0 < i /\ a IN lh_class k i ==>
    a IN lh_stage k i /\
    lh_code k (lh_edges k a r) IN lh_stage k i /\
    lh_elts k (lh_code k (lh_edges k a r)) = lh_edges k a r /\
    (!x. lh_code k (lh_orbit k a r x) IN lh_stage k i /\
         lh_elts k (lh_code k (lh_orbit k a r x)) = lh_orbit k a r x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_EL_SMALL) THEN
  SUBGOAL_THEN `lh_small (k:num->A->bool) i (lh_edges k a r)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_SUBSET_SMALL THEN
    EXISTS_TAC `lh_product (k:num->A->bool) (lh_el k a) (lh_el k a)` THEN
    ASM_SIMP_TAC[LH_PRODUCT_SMALL; SUBSET; LH_EDGES; LH_IN_PRODUCT; LH_EDGE;
                 IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. lh_small (k:num->A->bool) i (lh_orbit k a r x)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC LH_SUBSET_SMALL THEN EXISTS_TAC `lh_el (k:num->A->bool) a` THEN
    ASM_SIMP_TAC[SUBSET; LH_ORBIT; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_MESON_TAC[LH_SMALL_PACK; LH_CLASS_BOUND; SUBSET]);;

let LH_QUOT_DATA = prove
 (`!k:num->A->bool i a r. oc_sizes k /\ 0 < i /\ a IN lh_class k i ==>
    lh_data k i (lh_tag k 10 []) (lh_pair k a (lh_code k (lh_edges k a r)))
                (lh_code k (lh_range_q k i a r)) /\
    lh_elts k (lh_code k (lh_range_q k i a r)) = lh_range_q k i a r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`a:A`;`r:A`] LH_QUOT_FIELDS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_EL_SMALL) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `oc_sizes (k:num->A->bool) /\ 0 < i /\ a IN lh_class k i`)) THEN
  UNDISCH_TAC `oc_sizes (k:num->A->bool) /\ 0 < i /\ a IN lh_class k i` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(i = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `lh_small (k:num->A->bool) i (lh_range_q k i a r)` ASSUME_TAC THENL
   [REWRITE_TAC[LH_RANGE_Q] THEN MATCH_MP_TAC LH_MAP_SMALL THEN
    ASM_SIMP_TAC[LH_MK; LH_QCLASS; LH_TAG_STAGE; ALL; LH_NAT_STAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_code k (lh_range_q (k:num->A->bool) i a r) IN lh_stage k i /\
    lh_elts k (lh_code k (lh_range_q k i a r)) = lh_range_q k i a r`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_SMALL_PACK]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_DATA; LH_TAG_STAGE; ALL; LH_PAIR_STAGE] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`a:A`;`lh_code (k:num->A->bool) (lh_edges k a r)`] THEN
  ASM_REWRITE_TAC[LH_QUO_CARRIER; LH_RANGE_Q; IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL [ASM_MESON_TAC[LH_STAGE_VALID]; ASM_MESON_TAC[LH_STAGE_VALID]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `lh_code (k:num->A->bool) (lh_orbit k a r x)` THEN
  ASM_REWRITE_TAC[LH_MK] THEN ASM_MESON_TAC[LH_STAGE_VALID]);;

let LH_QUOT_LAWS = prove
 (`!k:num->A->bool i a r. oc_sizes k /\ a IN lh_class k i ==>
    lh_quot k i a r IN lh_class k i /\
    lh_el k (lh_quot k i a r) = lh_range_q k i a r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `i = 0` THENL
   [ASM_SIMP_TAC[LH_QUOT; LH_PRP_LAWS; LH_RANGE_Q; EXTENSION; IN_IMAGE; LH_MK] THEN MESON_TAC[];
    SUBGOAL_THEN `0 < i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`a:A`;`r:A`] LH_QUOT_DATA) THEN
    ASM_REWRITE_TAC[LH_QUOT] THEN MESON_TAC[LH_DATA_CLASS; LH_DATA_EL;
       ASSUME `oc_sizes (k:num->A->bool)`]]);;

let LH_MK_IN = prove
 (`!k:num->A->bool i a r x. oc_sizes k /\ a IN lh_class k i /\ x IN lh_el k a
    ==> lh_mk k i a r x IN lh_el k (lh_quot k i a r)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_QUOT_LAWS; LH_RANGE_Q; IN_IMAGE] THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]);;

let LH_CLASS_COMPARE = prove
 (`!k:num->A->bool i a r s x y. oc_sizes k /\ 0 < i /\ a IN lh_class k i
    ==> (lh_mk k i a r x = lh_mk k i a s y <=>
         lh_edges k a r = lh_edges k a s /\ lh_orbit k a r x = lh_orbit k a s y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!t. lh_valid (k:num->A->bool) a /\
    lh_valid k (lh_code k (lh_edges k a t)) /\
    lh_elts k (lh_code k (lh_edges k a t)) = lh_edges k a t /\
    (!u. lh_valid k (lh_code k (lh_orbit k a t u)) /\
         lh_elts k (lh_code k (lh_orbit k a t u)) = lh_orbit k a t u)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_QUOT_FIELDS; LH_STAGE_VALID]; ALL_TAC] THEN
  SUBGOAL_THEN `~(i = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `oc_sizes (k:num->A->bool) /\ 0 < i /\ a IN lh_class k i` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_MK; LH_QCLASS; LH_TAG_EQ; ALL; LH_NAT_VALID; CONS_11] THEN
  ASM_MESON_TAC[]);;

let LH_MK_EQ = prove
 (`!k:num->A->bool i a r x y. oc_sizes k /\ a IN lh_class k i /\
    x IN lh_el k a /\ y IN lh_el k a
    ==> (lh_mk k i a r x = lh_mk k i a r y <=> RSTC (lh_edge k a r) x y)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = 0` THENL
   [SUBGOAL_THEN `x:A = y` SUBST1_TAC THENL [ASM_MESON_TAC[LH_PROOF_IS_STAR]; REWRITE_TAC[RSTC_REFL]];
    SUBGOAL_THEN `0 < i` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[LH_CLASS_COMPARE; LH_ORBIT_EQ]]]);;
