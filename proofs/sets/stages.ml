(* Paper levels without an offset. No set is supported by k 0 = {}.
   Membership uses the handoff enumeration of the positive levels. *)

let LH_STAGE = new_definition
 `lh_stage (k:num->A->bool) i = oc_stage (oc_small (k i)) (lh_code k)`;;

let LH_VALID = new_definition
 `lh_valid (k:num->A->bool) y <=> ?i. y IN lh_stage k i`;;

let LH_MEM = new_definition
 `lh_mem (k:num->A->bool) = oc_mem (\n. oc_small (k (SUC n))) (lh_code k)`;;

let LH_ELTS = new_definition
 `lh_elts (k:num->A->bool) y = {x | lh_mem k x y}`;;

let LH_IN_ELTS = prove
 (`!k:num->A->bool x y. x IN lh_elts k y <=> lh_mem k x y`,
  REWRITE_TAC[LH_ELTS; IN_ELIM_THM]);;

let LH_STAGE_GENERATED = prove
 (`!k:num->A->bool i y.
     y IN lh_stage k i <=>
     ?s. s IN oc_small (k i) /\ s SUBSET lh_stage k i /\ y = lh_code k s`,
  REWRITE_TAC[LH_STAGE] THEN MATCH_ACCEPT_TAC
    (SPECL [`oc_small ((k:num->A->bool) i)`; `lh_code (k:num->A->bool)`]
       LH_STAGE_CASES));;

let LH_STAGE_ZERO = prove
 (`!k:num->A->bool. oc_sizes k ==> lh_stage k 0 = {}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN
  ONCE_REWRITE_TAC[LH_STAGE_GENERATED] THEN
  ASM_SIMP_TAC[LH_SIZES_ZERO; LH_SMALL_EMPTY]);;

let LH_STAGE_MONOTONE = prove
 (`!k:num->A->bool. oc_sizes k ==> !i j.
     i <= j ==> lh_stage k i SUBSET lh_stage k j`,
  REWRITE_TAC[LH_STAGE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_STAGE_MONO THEN ASM_MESON_TAC[LH_SUPPORT_MONO]);;

let LH_STAGE_BOUND = prove
 (`!k:num->A->bool. oc_sizes k ==> !i. lh_stage k i SUBSET k i`,
  REWRITE_TAC[LH_STAGE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_STAGE_LEAST THEN ASM_MESON_TAC[LH_CODE_BOUND]);;

let LH_MEM_WF = prove
 (`!k:num->A->bool. oc_sizes k ==> WF (lh_mem k)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_MEM] THEN
  MATCH_MP_TAC OC_WF THEN BETA_TAC THEN ASM_MESON_TAC[LH_CODE_INJ]);;

(* OC_PACK applies unchanged to the strengthened choice. *)
let LH_PACK_SUPPORTED = prove
 (`!k:num->A->bool i s.
     oc_sizes k /\ s IN oc_small (k i) /\ s SUBSET lh_stage k i
     ==> lh_code k s IN lh_stage k i /\ lh_elts k (lh_code k s) = s`,
  REPEAT STRIP_TAC THENL
   [ONCE_REWRITE_TAC[LH_STAGE_GENERATED] THEN ASM_MESON_TAC[];
    MP_TAC (SPECL [`k:num->A->bool`; `i:num`; `s:A->bool`] LH_SUPPORT_POS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THEN
    MP_TAC (SPECL [`\j. oc_small ((k:num->A->bool) (SUC j))`;
                   `lh_code (k:num->A->bool)`] OC_PACK) THEN
    BETA_TAC THEN ANTS_TAC THENL [ASM_MESON_TAC[LH_CODE_INJ]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `s:A->bool`]) THEN
    REWRITE_TAC[EXTENSION; LH_IN_ELTS; LH_MEM] THEN
    UNDISCH_TAC `s SUBSET lh_stage (k:num->A->bool) (SUC n)` THEN
    REWRITE_TAC[SUBSET; LH_STAGE; IN] THEN
    ASM_MESON_TAC[IN]]);;

(* Inverting generation recovers the actual, globally defined members. *)
let LH_STAGE_INVERSION = prove
 (`!k:num->A->bool i y.
     oc_sizes k /\ y IN lh_stage k i
     ==> lh_elts k y IN oc_small (k i) /\
         lh_elts k y SUBSET lh_stage k i /\ lh_code k (lh_elts k y) = y`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ONCE_REWRITE_TAC[LH_STAGE_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `lh_elts k (lh_code k (s:A->bool)) = s` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PACK_SUPPORTED]; ASM_REWRITE_TAC[]]);;

let LH_STAGE_TRANS = prove
 (`!k:num->A->bool i x y.
     oc_sizes k /\ y IN lh_stage k i /\ lh_mem k x y
     ==> x IN lh_stage k i`,
  MESON_TAC[LH_STAGE_INVERSION; LH_IN_ELTS; SUBSET]);;

let LH_VALID_EXT = prove
 (`!k:num->A->bool x y.
     oc_sizes k /\ lh_valid k x /\ lh_valid k y
     ==> (x = y <=> !z. lh_mem k z x <=> lh_mem k z y)`,
  REWRITE_TAC[LH_VALID; GSYM LH_IN_ELTS; GSYM EXTENSION] THEN
  MESON_TAC[LH_STAGE_INVERSION]);;

let LH_MEM_VALID = prove
 (`!k:num->A->bool x y.
     lh_mem k x y ==> lh_valid k x /\ lh_valid k y`,
  REWRITE_TAC[LH_MEM; OC_MEM; LH_VALID; LH_STAGE; IN] THEN
  MESON_TAC[REWRITE_RULE[IN] OC_INTRO]);;

(* Section 2.1.3. Descend through membership with the level i fixed. *)
let LH_VALID_BOUNDED = prove
 (`!k:num->A->bool. oc_sizes k ==> !i y.
     lh_valid k y /\ y IN k i ==> y IN lh_stage k i`,
  GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN
  MATCH_MP_TAC (REWRITE_RULE[WF_IND]
    (MATCH_MP LH_MEM_WF (ASSUME `oc_sizes (k:num->A->bool)`))) THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  REWRITE_TAC[LH_VALID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `j:num`) ASSUME_TAC) THEN
  SUBGOAL_THEN
   `lh_elts k y IN oc_small ((k:num->A->bool) j) /\
    lh_code k (lh_elts k y) = y`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_STAGE_INVERSION]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_elts k y IN oc_small ((k:num->A->bool) i)`
   ASSUME_TAC THENL [ASM_MESON_TAC[LH_CODE_LEVEL]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[LH_STAGE_GENERATED] THEN
  EXISTS_TAC `lh_elts (k:num->A->bool) y` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `lh_elts k y IN oc_small ((k:num->A->bool) i)` THEN
  REWRITE_TAC[LH_SMALL; SUBSET; LH_IN_ELTS] THEN
  ASM_MESON_TAC[LH_MEM_VALID]);;

let LH_STAGE_EXACT = prove
 (`!k:num->A->bool. oc_sizes k ==> !i.
     lh_valid k INTER k i = lh_stage k i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_INTER] THEN
  REWRITE_TAC[ISPEC `lh_valid (k:num->A->bool)` IN] THEN
  ASM_MESON_TAC[LH_VALID_BOUNDED; LH_STAGE_BOUND; SUBSET; LH_VALID]);;
