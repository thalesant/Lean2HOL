let LH_TRACK_PARAMS = new_definition
 `lh_track_params (ps:lh_entry list) (base:num->A) (c:lh_entry list) d <=>
   LENGTH ps <= LENGTH c /\ lh_shifted base (LENGTH c - LENGTH ps) d`;;

let LH_TRACK_START = prove
 (`!ps d:num->A. lh_track_params ps d ps d`,
  REWRITE_TAC[LH_TRACK_PARAMS; LE_REFL; SUB_REFL; LH_SHIFTED; FUN_EQ_THM; o_THM; ADD_CLAUSES]);;

let LH_TRACK_PUSH = prove
 (`!ps base:num->A c d a x. lh_track_params ps base c d ==>
     lh_track_params ps base (lh_ext c a) (lh_push x d)`,
  REWRITE_TAC[LH_TRACK_PARAMS; LH_EXT; LENGTH_APPEND; LENGTH; ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `a <= b ==> SUC b - a = SUC (b - a)`; LH_SHIFTED_PUSH] THEN
  ASM_ARITH_TAC);;

let LH_INPUT_LEGAL = prove
 (`!bs k:num->A->bool w e exp m r cap p fs ps h g c u a i js ds ts d base y.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k w r c d /\ lh_track_params ps base c d /\
    lh_input_trace exp m r cap p (lh_derives e m r cap) fs ps h g c u a bs i js ds ts /\
    y IN lh_samples k (lh_eval k w r) d ds
    ==> lh_index_domain k w r base fs
          (lh_index_at (lh_eval k w r) (lh_extend_tuple k d y) i ts)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_INPUT_TRACE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `y IN lh_samples (k:num->A->bool) (lh_eval k w r) d ds` THEN
  ASM_REWRITE_TAC[LH_SAMPLES; IN_SING; LH_IN_SIGMA] THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[LH_EXTEND_NIL] THEN MATCH_MP_TAC LH_TRACE_LEGAL THEN
    ASM_MESON_TAC[LH_TRACK_PARAMS]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) x /\ lh_fits k w r (lh_ext c d') (lh_push x d)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_U4_CAP; LH_VIS_MEMBER; LH_U4_PUSH]; ALL_TAC] THEN
  SUBGOAL_THEN `?xs. y' = lh_tuple (k:num->A->bool) xs /\ ALL (lh_valid k) xs` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_INPUT_CAP; LH_TYPED_SAMPLES]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_extend_tuple (k:num->A->bool) d y = lh_extend_tuple k (lh_push x d) y'`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`d:num->A`;`x:A`;`xs:A list`] LH_EXTEND_TUPLE_CONS) THEN
    ASM_REWRITE_TAC[LH_TUPLE]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LH_TRACK_PUSH]);;
