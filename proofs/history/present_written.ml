let LH_PRESENT_WRITTEN = prove
 (`!k:num->A->bool w v e exp m r cap wide ps h vs d code Z.
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap wide ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m wide ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\
    (!q. lh_prp k (q IN Z) = code q)
    ==> lh_predicate_presentation k ev d (lh_row_range vs) rows (lh_row_index vs)
          result Z (lh_written_at k v r d wide vs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PREDICATE_PRESENTATION; o_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`;`code:num#A list->A`;
    `j:num`] LH_REPACK_ALL) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; o_DEF]);;
