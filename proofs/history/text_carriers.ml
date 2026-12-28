(* The label uses the fresh declaration number and the level-one profile
   from Appendix A.7. No designation or preceding text type is needed. *)
let LH_TEXT_PROFILE = new_definition
 `lh_text_profile (k:num->A->bool) =
    lh_graph k (IMAGE (lh_nat k) (:num)) (\x. lh_nat k 0)`;;

let LH_TEXT_LABEL = new_definition
 `lh_text_label (k:num->A->bool) c =
    lh_tuple k [lh_family k c [] 0 1; lh_text_profile k; lh_nat k 0]`;;

let LH_TEXT_NODE = new_definition
 `lh_text_node (k:num->A->bool) c ns =
    lh_node k (lh_text_label k c) (MAP (lh_nat k) ns)`;;

let LH_TEXT_TYPE = new_definition
 `lh_text_type (k:num->A->bool) c s =
    lh_ty k 1 (lh_tag k 9 [lh_family k c [] 0 1;lh_text_profile k])
        (lh_code k {}) (lh_code k (IMAGE (lh_text_node k c) s))`;;

let LH_TEXT_STAGES = prove
 (`!k:num->A->bool c. oc_sizes k
    ==> lh_profile k 1 (lh_text_profile k) /\ lh_text_profile k IN lh_stage k 1 /\
        lh_family k c [] 0 1 IN lh_stage k 1 /\ lh_text_label k c IN lh_stage k 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_text_profile (k:num->A->bool) IN lh_stage k 1` ASSUME_TAC THENL
   [REWRITE_TAC[LH_TEXT_PROFILE] THEN MATCH_MP_TAC
      (GEN_ALL (DISCH_ALL (CONJUNCT1 (UNDISCH (SPEC_ALL LH_GRAPH_PACK))))) THEN
    ASM_SIMP_TAC[LH_NATS_SMALL;LH_NAT_STAGE;ARITH_RULE `0 < 1`]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_TEXT_LABEL;LH_TUPLE_STAGE;ALL;LH_FAMILY_STAGE;LH_NAT_STAGE;ARITH_RULE `0 < 1`] THEN
  REWRITE_TAC[LH_PROFILE;LH_TEXT_PROFILE] THEN
  EXISTS_TAC `\x:A. lh_nat (k:num->A->bool) 0` THEN ASM_SIMP_TAC[LH_NAT_STAGE;ARITH_RULE `0 < 1`]);;

let LH_TEXT_NODES_SMALL = prove
 (`!k:num->A->bool c s. oc_sizes k ==> lh_small k 1 (IMAGE (lh_text_node k c) s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_small (k:num->A->bool) 1 (lh_sequences k (IMAGE (lh_nat k) (:num)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LH_SEQUENCES_SMALL;LH_NATS_SMALL;ARITH_RULE `0 < 1`]; ALL_TAC] THEN
  MATCH_MP_TAC LH_SUBSET_SMALL THEN
  EXISTS_TAC `IMAGE (\x. lh_tag (k:num->A->bool) 7 [lh_text_label k c;x])
      (lh_sequences k (IMAGE (lh_nat k) (:num)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LH_MAP_SMALL THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LH_TAG_STAGE THEN ASM_SIMP_TAC[ALL;LH_TEXT_STAGES;ARITH_RULE `0 < 1`] THEN
    ASM_MESON_TAC[LH_SMALL_IN];
    REWRITE_TAC[SUBSET;IN_IMAGE;LH_SEQUENCES;IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `lh_tuple (k:num->A->bool) (MAP (lh_nat k) x')` THEN
    ASM_REWRITE_TAC[LH_TEXT_NODE;LH_NODE] THEN EXISTS_TAC `MAP (lh_nat (k:num->A->bool)) x'` THEN
    REWRITE_TAC[MEM_MAP;IN_UNIV] THEN MESON_TAC[]]);;

let LH_TEXT_DATA = prove
 (`!k:num->A->bool c s. oc_sizes k ==>
    lh_data k 1 (lh_tag k 9 [lh_family k c [] 0 1; lh_text_profile k])
       (lh_code k {}) (lh_code k (IMAGE (lh_text_node k c) s))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ISPECL [`k:num->A->bool`;`c:num`] LH_TEXT_STAGES)) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`1`;`IMAGE (lh_text_node (k:num->A->bool) c) s`] LH_SMALL_PACK) THEN
  ASM_SIMP_TAC[LH_TEXT_NODES_SMALL] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_DATA;LH_TAG_STAGE;ALL;ARITH_RULE `0 < 1`;LH_SMALL_PACK;LH_EMPTY_SMALL] THEN
  DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`c:num`;`[]:num list`;`0`;
     `lh_family (k:num->A->bool) c [] 0 1`;`lh_text_profile (k:num->A->bool)`] THEN
  ASM_SIMP_TAC[LH_IND_CARRIER; LH_FAMILY_VALID; IN_IMAGE] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_STAGE_VALID]; REPEAT STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`0`;`MAP (lh_nat (k:num->A->bool)) x`] THEN
  ASM_SIMP_TAC[ALL_MAP; o_DEF; LH_NAT_VALID; ALL_T; LH_TEXT_NODE; LH_TEXT_LABEL]);;

let LH_TEXT_TYPE_LAWS = prove
 (`!k:num->A->bool c s. oc_sizes k
    ==> lh_text_type k c s IN lh_class k 1 /\
        lh_el k (lh_text_type k c s) = IMAGE (lh_text_node k c) s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_TEXT_TYPE;LH_DATA_CLASS;LH_DATA_EL;LH_TEXT_DATA;
    LH_SMALL_PACK;LH_TEXT_NODES_SMALL] THEN ASM_MESON_TAC[LH_SMALL_PACK;LH_TEXT_NODES_SMALL]);;

let LH_TEXT_NODE_EQ = prove
 (`!k:num->A->bool c ns ms. oc_sizes k
    ==> (lh_text_node k c ns = lh_text_node k c ms <=> ns = ms)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) (lh_text_label k c)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_STAGE_VALID; LH_TEXT_STAGES]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_TEXT_NODE; LH_NODE_EQ; ALL_MAP; o_DEF; LH_NAT_VALID; ALL_T] THEN
  MATCH_MP_TAC (TAUT `(p ==> q) /\ (q ==> p) ==> (p <=> q)`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `lh_nat (k:num->A->bool)` INJECTIVE_MAP) THEN
    ASM_SIMP_TAC[LH_NAT_EQ] THEN MESON_TAC[]; SIMP_TAC[]]);;

let LH_TEXT_NODE_OWNER = prove
 (`!k:num->A->bool c ns. oc_sizes k ==>
    lh_public_node k (lh_text_node k c ns) c 0 (MAP (lh_nat k) ns)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_PUBLIC_NODE] THEN
  MAP_EVERY EXISTS_TAC [`[]:num list`;`0`;`1`;`lh_text_profile (k:num->A->bool)`] THEN
  ASM_SIMP_TAC[LH_TEXT_NODE; LH_TEXT_LABEL;ALL_MAP;o_DEF;LH_NAT_VALID;ALL_T] THEN
  ASM_MESON_TAC[LH_STAGE_VALID; LH_TEXT_STAGES]);;
