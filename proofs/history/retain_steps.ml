let LH_RETAIN_STEPS = prove
 (`!k:num->A->bool h v d b tab D c desc w r wide q.
    oc_sizes k /\ 0 < h /\ lh_presents k h v d b tab /\
    (!i. D i ==> lh_track k h (b (FST i)) (desc i)
       (\n. lh_level_view k h v d b tab n i) (c i)) /\
    ALL (lh_first_legal k v d D) (tab (FST q)) /\
    (!n. MAP (lh_seen k v d c n) (tab (FST q)) =
         MAP (\a. lh_written_view k w r d n (lh_fields a)) (lh_ctors (EL (FST q) wide)))
    ==> lh_written_steps k w r d wide h b (lh_level_view k h v d b tab) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_WRITTEN_STEPS] THEN
  CONJ_TAC THENL [REWRITE_TAC[LH_LEVEL_VIEW; LH_LAYERS]; ALL_TAC] THEN GEN_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`h:num`;`v:(num->A)->lh_term->A`;`d:num->A`;
    `b:num->A`;`tab:num->(lh_slot list)list`;`c:num#A list->A`;`D:num#A list->bool`;
    `n:num`;`q:num#A list`] LH_OBSERVE_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_TRACK_SHOWS THEN
  MAP_EVERY EXISTS_TAC [`(desc:num#A list->A) i`;`\m. lh_level_view (k:num->A->bool) h v d b tab m i`] THEN
  ASM_SIMP_TAC[]);;
