(* A filled truth rule has an actual list of fields in the comparison
   table. Preserve the result at the end of that same list. *)
let LH_FILLED_WRITTEN = prove
 (`!k:num->A->bool w v e exp m r cap wide ps h vs d code Z s.
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap wide ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m wide ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\
    (!j. j IN lh_row_range vs ==> lh_layout k ev (SUC cap) d (rows j)) /\
    (!q. lh_prp k (q IN Z) = code q) /\
    s IN lh_shape_set k ev d (lh_row_range vs) rows /\ lh_filled k ev d rows s Z
    ==> lh_row_number k s IN lh_row_range vs /\
         ?ys. lh_written_at k v r d wide vs
           (lh_shape_index k ev d (lh_row_index vs) result s) (lh_row_number k s) ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `pick = lh_pick_row e exp m r cap wide ps h vs` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_eval (k:num->A->bool) w r`;`SUC cap`;`d:num->A`;
    `lh_row_range vs`;`FST o lh_at_row vs pick`;`s:A`] LH_SHAPE_LAYOUT) THEN
  ASM_REWRITE_TAC[LT_0] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`;`code:num#A list->A`;
    `lh_row_number (k:num->A->bool) s`] LH_REPACK_ALL) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_FILLED]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN
  ASM_REWRITE_TAC[LH_SHAPE_TARGET; LH_SHAPE_INDEX; LET_DEF; LET_END_DEF; o_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN ASM_MESON_TAC[]);;
