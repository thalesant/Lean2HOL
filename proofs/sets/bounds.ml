(* Two checks on the packing rule. The same small set can be packed at
   a later stage, but the countable sequence of universes cannot be packed. *)

let LH_REPACK = prove
 (`!k:num->A->bool i j y.
     oc_sizes k /\ i <= j /\ y IN lh_stage k i
     ==> lh_elts k y SUBSET lh_stage k j /\ lh_elts k y <_c k j /\
         lh_code k (lh_elts k y) = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `y IN lh_stage (k:num->A->bool) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_STAGE_MONOTONE; SUBSET];
    ASM_MESON_TAC[LH_STAGE_INVERSION; LH_SMALL]]);;

let LH_UNIVERSE_OUTSIDE = prove
 (`!k:num->A->bool. oc_sizes k ==> !i.
     ~(lh_universe k i IN lh_stage k i)`,
  MESON_TAC[LH_UNIVERSE_MEMBERS; LH_MEM_WF; WF_ANTISYM]);;

let LH_UNIVERSES_UNBOUNDED = prove
 (`!k:num->A->bool. oc_sizes k ==> !i.
     ~(IMAGE (\n. lh_universe k (SUC n)) (:num) SUBSET lh_stage k i)`,
  GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  ASM_MESON_TAC[LH_STAGE_MONOTONE; SUBSET; LH_UNIVERSE_OUTSIDE;
                ARITH_RULE `i <= SUC i`]);;

let LH_NO_UNIVERSE_SET = prove
 (`!k:num->A->bool. oc_sizes k
     ==> (!i. IMAGE (\n. lh_universe k (SUC n)) (:num) <_c k (SUC i)) /\
         ~(?y. lh_valid k y /\
               lh_elts k y = IMAGE (\n. lh_universe k (SUC n)) (:num))`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN
    TRANS_TAC CARD_LET_TRANS `(:num)` THEN REWRITE_TAC[CARD_LE_IMAGE] THEN
    UNDISCH_TAC `oc_sizes (k:num->A->bool)` THEN
    REWRITE_TAC[OC_SIZES] THEN MESON_TAC[];
    REWRITE_TAC[LH_VALID] THEN
    ASM_MESON_TAC[LH_STAGE_INVERSION; LH_UNIVERSES_UNBOUNDED]]);;
