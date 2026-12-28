let LH_PREDICATE_COPIES = prove
 (`!k:num->A->bool w v e exp m r cap wide ps h vs d code c.
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let sys = lh_truth_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result in
    let direct = lh_pred_header k ev d (lh_row_range vs) rows (lh_row_index vs) result in
    let X = lh_generated sys DIFF lh_copy_mask c and P = lh_copy_truths k c code in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k w e m r cap /\ lh_realization k v e m r cap /\
    lh_realization k v exp m r cap /\ lh_check_families e m r cap wide ps h /\
    lh_fits k w r ps d /\ lh_fits k v r ps d /\ lh_completes k v r m wide ps d code /\
    (!q. code q IN lh_class k 0) /\ lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ lh_leval r h = 0 /\
    (!q. ~c (FST q) ==> code q = direct q) /\
    (!q j ys. lh_index_domain k w r d wide q /\ c (FST q) /\ j IN lh_row_range vs /\
              lh_written_at k v r d wide vs q j ys ==> lh_star k IN lh_el k (code q)) /\
    lh_copy_data k sys c X P
    ==> (!q. direct q = code q) /\ lh_generated sys = lh_mix c X P /\
        (!R. (!a. lh_enabled sys a /\ lh_needs sys a (lh_mix c X P) /\
                 (!p. p IN lh_positions sys a ==> R (lh_input_at sys a p))
                 ==> R (lh_out sys a))
             ==> !q. q IN lh_mix c X P ==> R q)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PRED_HEADER; GSYM LH_TRUTH_GENERATED] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`] in
  MP_TAC(ISPECL params LH_COMPILED_INDICES) THEN
  MP_TAC(ISPECL params LH_COMPILED_LAYOUT) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_LAYOUT_HEIGHT] THEN DISCH_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `pick = lh_pick_row e exp m r cap wide ps h vs` THEN
  ABBREV_TAC `sys = lh_truth_rules (k:num->A->bool) (lh_eval k w r) d (lh_row_range vs)
     (FST o lh_at_row vs pick) (lh_row_index vs) (SND o lh_at_row vs pick)` THEN
  ABBREV_TAC `X = lh_generated (sys:(num,A,A list,A)lh_system) DIFF lh_copy_mask c` THEN
  ABBREV_TAC `P = lh_copy_truths (k:num->A->bool) c code` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`sys:(num,A,A list,A)lh_system`;`c:num->bool`;
    `code:num#A list->A`] LH_MIX_CODES) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`sys:(num,A,A list,A)lh_system`;`c:num->bool`;
    `P:num#A list->bool`] LH_FROZEN_TRUTH) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [EXPAND_TAC "sys" THEN MATCH_MP_TAC LH_PUBLIC_INTROS THEN EXISTS_TAC `SUC cap` THEN
    ASM_REWRITE_TAC[LT_0] THEN X_GEN_TAC `s:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
      `e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
      `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`;`code:num#A list->A`;
      `lh_mix c (X:num#A list->bool) P`;`s:A`] LH_FILLED_WRITTEN) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[LH_COPY_TRUTHS; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;
