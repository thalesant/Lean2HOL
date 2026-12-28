(* Build the three laws in the current syntax. A future specialization
   can use them without inspecting this block's compact representation. *)
let LH_RETAIN_POSITIVE = prove
 (`!k:num->A->bool w v e exp m r cap wide ps h vs d args.
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs and tab = lh_ordered_table wide (\i j. FST (pick i j)) in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let t = lh_level_view k l ev d b tab in
    let desc = lh_original_desc k l b args in
    let code = lh_direct_header k l ev d b tab (lh_row_range vs) rows
                      (lh_row_index vs) result (lh_row_tag vs) desc in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k w e m r cap /\ lh_realization k v e m r cap /\
    lh_realization k v exp m r cap /\ lh_check_families e m r cap wide ps h /\
    lh_fits k w r ps d /\ lh_fits k v r ps d /\ lh_completes k v r m wide ps d code /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ 0 < l
    ==> !q. D q ==>
      lh_track k l (b (FST q)) (desc q) (\n. t n q) (code q) /\
      lh_written_steps k v r d wide l b t q /\
      lh_written_cases k v r d wide vs b code t q`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`] in
  MP_TAC(ISPECL params LH_COMPILED_READY) THEN
  MP_TAC(ISPECL params LH_COMPILED_INDICES) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `pick = lh_pick_row e exp m r cap wide ps h vs` THEN
  ABBREV_TAC `l = lh_leval r h` THEN
  ABBREV_TAC `b = lh_original_label (k:num->A->bool) l r vs` THEN
  ABBREV_TAC `tab = lh_ordered_table wide (\i j. FST ((pick:num->num->lh_slot list#lh_term list) i j))` THEN
  ABBREV_TAC `D = lh_index_domain (k:num->A->bool) w r d wide` THEN
  ABBREV_TAC `code = lh_direct_header (k:num->A->bool) l (lh_eval k w r) d b tab
     (lh_row_range vs) (FST o lh_at_row vs pick) (lh_row_index vs)
     (SND o lh_at_row vs pick) (lh_row_tag vs) (lh_original_desc k l b args)` THEN
  SUBGOAL_THEN `!q. lh_original_desc (k:num->A->bool) l b args q IN lh_stage k l`
    ASSUME_TAC THENL [EXPAND_TAC "b" THEN ASM_SIMP_TAC[LH_ORIGINAL_SMALL]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. code q IN lh_class (k:num->A->bool) l /\
    lh_el k (code q) = lh_fiber (lh_direct_rules k l (lh_eval k w r) d b tab
      (lh_row_range vs) (FST o lh_at_row vs pick) (lh_row_index vs)
      (SND o lh_at_row vs pick) (lh_row_tag vs)) q` ASSUME_TAC THENL
   [EXPAND_TAC "code" THEN GEN_TAC THEN MATCH_MP_TAC LH_DIRECT_REALIZE THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. lh_track (k:num->A->bool) l (b (FST q))
     (lh_original_desc k l b args q) (\n. lh_level_view k l (lh_eval k w r) d b tab n q)
     (code q)` ASSUME_TAC THENL
   [EXPAND_TAC "code" THEN GEN_TAC THEN MATCH_MP_TAC LH_DIRECT_TRACK THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
      `e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
      `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`;`code:num#A list->A`;
      `FST (q:num#A list)`] LH_WRITTEN_TABLE) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[LH_INDEX_DOMAIN; LH_DERIVATION_SUPPORT; LH_PREPARED;
       LH_REGISTER_LAWS; LH_REGISTER]; STRIP_TAC] THEN
    MATCH_MP_TAC LH_RETAIN_STEPS THEN
    MAP_EVERY EXISTS_TAC [`D:num#A list->bool`;`code:num#A list->A`;
      `lh_original_desc (k:num->A->bool) l b args`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_DIRECT_READY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`l:num`;`lh_eval (k:num->A->bool) w r`;`d:num->A`;
    `b:num->A`;`tab:num->(lh_slot list)list`;`lh_row_range vs`;`FST o lh_at_row vs pick`;
    `lh_row_index vs`;`SND o lh_at_row vs pick`;`lh_row_tag vs`;`D:num#A list->bool`;
    `code:num#A list->A`;`lh_written_at (k:num->A->bool) v r d wide vs`] LH_RETAIN_ROWS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[LH_TARGETS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
      `e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
      `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`;`code:num#A list->A`;
      `j:num`] LH_REPACK_ALL) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; o_THM];
    DISCH_THEN(MP_TAC o SPEC `q:num#A list`) THEN
    ASM_REWRITE_TAC[LH_SEQUENCE; LH_WRITTEN_CASES]]);;
