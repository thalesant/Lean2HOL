let LH_DIRECT_ROW = prove
 (`!zs k:num->A->bool w v e exp m r cap fs ps h i js ss slots ts d code.
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap fs ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m fs ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
        fs ps h ps ps I i js zs ss slots ts
    ==> (!x. x IN lh_choices k (lh_eval k w r) d slots ==>
         let b = code o lh_port_target k (lh_eval k w r) d slots 0 x in
         lh_wired k (lh_eval k w r) d slots 0 x b /\
         (!ys. lh_actual_fields k (lh_eval k w r) d slots 0 x b ys <=>
          lh_match_given k slots x ys /\ ?u. lh_walk_fields k v r d zs ys u)) /\
        (!ys u. lh_walk_fields k v r d zs ys u ==>
          lh_index_at (lh_eval k v r) u i js =
          lh_index_at (lh_eval k w r) (lh_extend_tuple k d (lh_field_tuple k slots ys)) i ts)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (lh_slot_reads (lh_vocab e) r) slots /\ ALL (lh_reads (lh_vocab e) r) ts`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC LH_TRACE_READS THEN ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_PREPARED;
      LH_REGISTER_LAWS; LH_REGISTER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`slots:lh_slot list`;`lh_vocab e`;`r:num->num`;`k:num->A->bool`;
      `w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`] LH_REBASE_SLOTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x. lh_port_target (k:num->A->bool) (lh_eval k w r) d slots 0 x =
                     lh_port_target k (lh_eval k v r) d slots 0 x` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`zs:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;`e:lh_item list`;
    `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;
    `h:lh_level`;`i:num`;`js:lh_term list`;`ss:lh_shape list`;
    `slots:lh_slot list`;`ts:lh_term list`;`d:num->A`;`x:A`;`code:num#A list->A`] LH_ROW_REALIZED) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ts:lh_term list`;`lh_vocab e`;`r:num->num`;`k:num->A->bool`;
      `w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`] LH_REBASE_ARGS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`zs:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;`exp:lh_item list`;
     `m:num`;`r:num->num`;`cap:num`;`lh_derives e m r cap`;`fs:lh_family list`;
     `ps:lh_entry list`;`h:lh_level`;`ps:lh_entry list`;`ps:lh_entry list`;`I:num->num`;
     `i:num`;`js:lh_term list`;`ss:lh_shape list`;`slots:lh_slot list`;`ts:lh_term list`;
     `d:num->A`;`ys:A list`;`u:num->A`] LH_WRITTEN_INDICES) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_INDEX_AT]]);;
