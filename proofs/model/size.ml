(* The predicates of classes are stored by the table. Their codes can
   always be recovered one stage higher, including at a source ceiling. *)
let LH_EL_POINTS = prove
 (`!k:num->A->bool. oc_sizes k
     ==> lh_el k (lh_bot k) = {} /\ lh_el k (lh_top k) = {lh_star k} /\
         (!i. lh_el k (lh_sort k i) = lh_class k i)`,
  REWRITE_TAC[LH_EL; LH_DECODE_POINTS]);;

let LH_BASIC_STAGE = prove
 (`!k:num->A->bool h. oc_sizes k /\ 0 < h
     ==> lh_bot k IN lh_stage k h /\ lh_top k IN lh_stage k h /\
         lh_star k IN lh_stage k h /\ (!i. lh_sort k i IN lh_stage k h)`,
  SIMP_TAC[LH_BOT; LH_TOP; LH_STAR; LH_SORT; LH_TAG_STAGE; ALL; LH_NAT_STAGE]);;

let LH_DATA_STAGE = prove
 (`!k:num->A->bool h b d s.
     oc_sizes k /\ lh_data k h b d s ==> lh_ty k h b d s IN lh_stage k h`,
  REWRITE_TAC[LH_DATA; LH_TY] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  SUBGOAL_THEN `0 < h` ASSUME_TAC THENL [ASM_MESON_TAC[LH_STAGE_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_TAG_STAGE; ALL; LH_NAT_STAGE]);;

let LH_DATA_EL = prove
 (`!k:num->A->bool h b d s.
     oc_sizes k /\ lh_data k h b d s ==> lh_el k (lh_ty k h b d s) = lh_elts k s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_DATA_FIELDS) THEN
  ASM_SIMP_TAC[LH_EL; LH_DECODE_TY]);;

let LH_RAW_EL = prove
 (`!k:num->A->bool h a d b e.
     oc_sizes k /\ lh_ready k h a d b e
     ==> lh_el k (lh_raw k a d b e) = lh_functions k a d e`,
  REWRITE_TAC[LH_EL] THEN MESON_TAC[LH_DECODE_RAW]);;

let LH_CLASS_BOUND = prove
 (`!k:num->A->bool h. oc_sizes k /\ 0 < h
     ==> lh_class k h SUBSET lh_stage k h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`; `h:num`; `z:A`] LH_CLASS_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[LH_BASIC_STAGE; LH_DATA_STAGE; LH_RAW_STAGE]);;

let LH_CLASS_SMALL = prove
 (`!k:num->A->bool. oc_sizes k ==> !i. lh_small k (SUC i) (lh_class k i)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = 0` THENL
   [ASM_REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS] THEN MATCH_MP_TAC LH_FINITE_SMALL THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET;
                 LT_0; LH_BASIC_STAGE];
    SUBGOAL_THEN `0 < i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LH_SUBSET_SMALL THEN EXISTS_TAC `lh_stage (k:num->A->bool) i` THEN
    ASM_SIMP_TAC[LH_CLASS_BOUND; LH_PACKABLE; LH_STAGE_MONOTONE;
                 ARITH_RULE `i <= SUC i`] THEN
    TRANS_TAC CARD_LET_TRANS `(k:num->A->bool) i` THEN
    ASM_SIMP_TAC[CARD_LE_SUBSET; LH_STAGE_BOUND; LH_SIZES_LT]]);;

let LH_CLASS_CODE = new_definition
 `lh_class_code (k:num->A->bool) i = lh_code k (lh_class k i)`;;

let LH_CLASS_PACK = prove
 (`!k:num->A->bool i. oc_sizes k
     ==> lh_class_code k i IN lh_stage k (SUC i) /\
         lh_elts k (lh_class_code k i) = lh_class k i`,
  REWRITE_TAC[LH_CLASS_CODE] THEN MESON_TAC[LH_CLASS_SMALL; LH_SMALL_PACK]);;

let LH_EL_SMALL = prove
 (`!k:num->A->bool h a.
     oc_sizes k /\ 0 < h /\ a IN lh_class k h ==> lh_small k h (lh_el k a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`; `h:num`; `a:A`] LH_CLASS_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
    (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC)) THENL
   [ASM_SIMP_TAC[LH_EL_POINTS] THEN MATCH_MP_TAC LH_FINITE_SMALL THEN
    ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; LH_BASIC_STAGE];
    ASM_SIMP_TAC[LH_EL_POINTS] THEN
    MP_TAC(SPECL [`k:num->A->bool`] LH_CLASS_SMALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `h-1`) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < h ==> SUC (h-1) = h`];
    ASM_SIMP_TAC[LH_DATA_EL] THEN ASM_MESON_TAC[LH_DATA; LH_ELTS_SMALL];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_RAW_EL; LH_READY_BOUNDS]]);;

let LH_SIZE = prove
 (`!k:num->A->bool i h a.
     oc_sizes k /\ 0 < h /\ i <= h /\ a IN lh_class k i
     ==> a IN lh_stage k h /\ lh_small k h (lh_el k a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `i = 0` THENL
   [UNDISCH_TAC `a IN lh_class (k:num->A->bool) i` THEN
    ASM_REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[LH_EL_POINTS; LH_BASIC_STAGE; LH_EMPTY_SMALL] THEN
    MATCH_MP_TAC LH_FINITE_SMALL THEN
    ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; LH_BASIC_STAGE];
    SUBGOAL_THEN `0 < i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[LH_STAGE_MONOTONE; LH_CLASS_BOUND; SUBSET];
      ASM_MESON_TAC[LH_EL_SMALL; LH_SMALL_LIFT]]]);;

let LH_TYPE_VALID = prove
 (`!k:num->A->bool i a. oc_sizes k /\ a IN lh_class k i ==> lh_valid k a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `SUC i`; `a:A`] LH_SIZE) THEN
  ASM_SIMP_TAC[LT_0; ARITH_RULE `i <= SUC i`; LH_STAGE_VALID] THEN
  MESON_TAC[LH_STAGE_VALID]);;

(* The least predicate closed under coding finite sets. *)
let LH_HF = new_definition
 `lh_hf (k:num->A->bool) x <=>
    !p. (!s. FINITE s /\ s SUBSET p ==> lh_code k s IN p) ==> x IN p`;;

let LH_HF_PACK = prove
 (`!k:num->A->bool s.
     FINITE s /\ (!x. x IN s ==> lh_hf k x) ==> lh_hf k (lh_code k s)`,
  REWRITE_TAC[LH_HF; SUBSET] THEN MESON_TAC[]);;

let LH_HF_PAIR = prove
 (`!k:num->A->bool x y.
     lh_hf k x /\ lh_hf k y ==> lh_hf k (lh_pair k x y)`,
  REWRITE_TAC[LH_PAIR] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT (MATCH_MP_TAC LH_HF_PACK THEN
          ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
          REPEAT CONJ_TAC));;

let LH_HF_NAT = prove
 (`!k:num->A->bool n. lh_hf k (lh_nat k n)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LH_NAT] THEN
  MATCH_MP_TAC LH_HF_PACK THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY]);;

let LH_ZERO_FINITE = prove
 (`!k:num->A->bool a. oc_sizes k /\ a IN lh_class k 0
     ==> lh_hf k a /\ FINITE (lh_el k a) /\
         (!v. v IN lh_el k a ==> lh_hf k v) /\ lh_hf k (lh_code k (lh_el k a))`,
  REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN SUBST1_TAC)) THEN
  ASM_SIMP_TAC[LH_EL_POINTS; FINITE_EMPTY; FINITE_SING; NOT_IN_EMPTY; FORALL_IN_INSERT] THEN
  REWRITE_TAC[LH_BOT; LH_TOP; LH_STAR; LH_TAG; LH_TUPLE] THEN
  REPEAT CONJ_TAC THEN
  REPEAT (FIRST [MATCH_MP_TAC LH_HF_PAIR; MATCH_MP_TAC LH_HF_PACK] THEN
          REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
                      LH_HF_NAT] THEN REPEAT CONJ_TAC));;

let LH_TRUTH_POS = prove
 (`!k:num->A->bool h a.
     oc_sizes k /\ 0 < h /\ a IN lh_class k h /\ a IN lh_truths k
     ==> a = lh_top k`,
  REWRITE_TAC[LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:num->A->bool`; `h:num`; `lh_bot (k:num->A->bool)`] LH_CLASS_LABEL) THEN
  SUBGOAL_THEN `lh_bot (k:num->A->bool) IN lh_class k h` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_BOT; LH_TOP; LH_SORT; LH_TAG_EQ; ALL; LH_NAT_VALID; LH_LABEL_TAG] THEN
  ASM_ARITH_TAC);;

(* A carrier has a single kind. Group the five type tags under 2.
   The other four values 4, 6, 7 and 8 have their original labels. *)
let LH_KIND = new_definition
 `lh_kind (k:num->A->bool) x =
    if lh_label k x IN {0,1,2,3,5} then 2 else lh_label k x`;;

let LH_TYPE_KIND = prove
 (`!k:num->A->bool i a. oc_sizes k /\ a IN lh_class k i ==> lh_kind k a = 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_CLASS_LABEL) THEN
  REWRITE_TAC[LH_KIND; IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_MESON_TAC[LH_BASIC_LABELS]);;

let LH_STAR_KIND = prove
 (`!k:num->A->bool. oc_sizes k ==> lh_kind k (lh_star k) = 4`,
  SIMP_TAC[LH_KIND; LH_BASIC_LABELS; IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let LH_STAR_NOT_TYPE = prove
 (`!k:num->A->bool. oc_sizes k ==> !i. ~(lh_star k IN lh_class k i)`,
  MESON_TAC[LH_TYPE_KIND; LH_STAR_KIND; ARITH_RULE `~(2 = 4)`]);;

let LH_OTHER_KIND = prove
 (`!k:num->A->bool j x.
     j IN {6,7,8} /\ lh_label k x = j ==> lh_kind k x = j`,
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; LH_KIND] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let LH_DATA_KIND = prove
 (`!k:num->A->bool h b d s.
     oc_sizes k /\ lh_data k h b d s
     ==> ?j. j IN {7,8} /\ !v. v IN lh_elts k s ==> lh_kind k v = j`,
  REWRITE_TAC[LH_DATA] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `7`; EXISTS_TAC `8`] THEN REWRITE_TAC[IN_INSERT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_OTHER_KIND THEN REWRITE_TAC[IN_INSERT] THEN
  ASM_MESON_TAC[LH_IND_LABEL; LH_QUO_LABEL]);;

let LH_CARRIER_KIND = prove
 (`!k:num->A->bool i a.
     oc_sizes k /\ a IN lh_class k i
     ==> a = lh_top k \/
         ?j. j IN {2,6,7,8} /\ !v. v IN lh_el k a ==> lh_kind k v = j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `i = 0` THENL
   [UNDISCH_TAC `a IN lh_class (k:num->A->bool) i` THEN
    ASM_REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_SIMP_TAC[LH_EL_POINTS; NOT_IN_EMPTY] THEN
    DISJ2_TAC THEN EXISTS_TAC `2` THEN REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `a:A`] LH_CLASS_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
    (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC)) THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THENL
   [EXISTS_TAC `2` THEN ASM_SIMP_TAC[LH_EL_POINTS; IN_INSERT] THEN
    ASM_MESON_TAC[LH_TYPE_KIND];
    ASM_SIMP_TAC[LH_DATA_EL] THEN ASM_MESON_TAC[LH_DATA_KIND; IN_INSERT];
    EXISTS_TAC `6` THEN REWRITE_TAC[IN_INSERT] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_OTHER_KIND THEN REWRITE_TAC[IN_INSERT] THEN
    ASM_MESON_TAC[LH_FUNCTIONS_LABEL; LH_RAW_EL]]);;

let LH_PROOF_POINT = prove
 (`!k:num->A->bool i a.
     oc_sizes k /\ a IN lh_class k i ==> (lh_star k IN lh_el k a <=> a = lh_top k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_CARRIER_KIND) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  SUBGOAL_THEN `lh_star (k:num->A->bool) IN lh_el k (lh_top k) /\
                lh_kind k (lh_star k) = 4` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_EL_POINTS; IN_SING; LH_STAR_KIND]; ALL_TAC] THEN
  ASM_MESON_TAC[ARITH_RULE `~(4=2) /\ ~(4=6) /\ ~(4=7) /\ ~(4=8)`]);;
