(* Only coordinates selected by C need earlier laws. The observations
   and decoded fibers on the originals come from the direct system. *)
let LH_POSITIVE_COPIES = prove
 (`!k:num->A->bool w v e exp m r cap wide ps h vs d code args C t.
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs and tab = lh_ordered_table wide (\i j. FST (pick i j)) in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let desc = lh_original_desc k l b args in
    let direct = lh_direct_header k l ev d b tab (lh_row_range vs) rows
                      (lh_row_index vs) result (lh_row_tag vs) desc in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k w e m r cap /\ lh_realization k v e m r cap /\
    lh_realization k v exp m r cap /\ lh_check_families e m r cap wide ps h /\
    lh_fits k w r ps d /\ lh_fits k v r ps d /\ lh_completes k v r m wide ps d code /\
    (!q. code q IN lh_class k l) /\ lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ 0 < l /\
    (!q. D q /\ ~C q ==> code q = direct q) /\
    (!q. D q /\ C q ==>
      lh_track k l (b (FST q)) (desc q) (\n. t n q) (code q) /\
      lh_written_steps k v r d wide l b t q /\
      lh_written_cases k v r d wide vs b code t q)
    ==> !q. D q ==> direct q = code q /\
        (C q ==> lh_sequence k l ev d b tab q = lh_series k (\n. t n q))`,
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
  ABBREV_TAC `profile = \n q. if (C:num#A list->bool) q then (t:num->num#A list->A) n q
         else lh_level_view k l (lh_eval k w r) d b tab n q` THEN
  SUBGOAL_THEN `!q. (D:num#A list->bool) q /\ C q ==>
                lh_written_cases (k:num->A->bool) v r d wide vs b code profile q` ASSUME_TAC THENL
   [EXPAND_TAC "profile" THEN REWRITE_TAC[LH_WRITTEN_CASES] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_WRITTEN_CASES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`;`code:num#A list->A`;
    `b:num->A`;`tab:num->(lh_slot list)list`;`D:num#A list->bool`;`C:num#A list->bool`;
    `profile:num->num#A list->A`] LH_WRITTEN_PRIOR) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_TAC `fields:A->A list->bool`) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`l:num`;`lh_eval (k:num->A->bool) w r`;`d:num->A`;
    `b:num->A`;`tab:num->(lh_slot list)list`;`lh_row_range vs`;`FST o lh_at_row vs pick`;
    `lh_row_index vs`;`SND o lh_at_row vs pick`;`lh_row_tag vs`;`D:num#A list->bool`;
    `C:num#A list->bool`;`code:num#A list->A`;`profile:num->num#A list->A`;
    `lh_original_desc (k:num->A->bool) l b args`;`fields:A->A list->bool`] LH_RESTORE_DATA) THEN
  SUBGOAL_THEN `!q. lh_original_desc (k:num->A->bool) l b args q IN lh_stage k l`
    ASSUME_TAC THENL [EXPAND_TAC "b" THEN ASM_SIMP_TAC[LH_ORIGINAL_SMALL]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[LH_TARGETS] THEN ASM_MESON_TAC[];
      GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "profile" THEN
      ASM_CASES_TAC `(C:num#A list->bool) q` THEN ASM_REWRITE_TAC[] THENL
       [ASM_MESON_TAC[]; ASM_SIMP_TAC[LH_DIRECT_TRACK]];
      REWRITE_TAC[LH_OBSERVATIONS] THEN GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "profile" THEN
      ASM_CASES_TAC `(C:num#A list->bool) q` THEN ASM_REWRITE_TAC[] THEN
      DISJ2_TAC THEN
      MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
        `e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
        `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`;`code:num#A list->A`;
        `FST (q:num#A list)`] LH_WRITTEN_TABLE) THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
       [ASM_MESON_TAC[LH_INDEX_DOMAIN; LH_DERIVATION_SUPPORT; LH_PREPARED;
          LH_REGISTER_LAWS; LH_REGISTER];
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_WRITTEN_STEPS]];
      GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[LH_DIRECT_REALIZE]];
    DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `q:num#A list`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN EXPAND_TAC "profile" THEN ASM_REWRITE_TAC[]]);;
