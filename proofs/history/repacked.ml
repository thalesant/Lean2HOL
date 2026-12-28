(* Repack a written list in its current layout. A change of layout
   need not preserve the tuple of ordinary fields. *)
let LH_WRITTEN_CASE = new_definition
 `lh_written_case (k:num->A->bool) v r d zs i js q ys <=>
    ?u. lh_walk_fields k v r d zs ys u /\ q = lh_index_at (lh_eval k v r) u i js`;;

let LH_REPACK_ROW = prove
 (`!zs k:num->A->bool w v e exp m r cap fs ps h i js ss slots ts d code.
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap fs ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m fs ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
        fs ps h ps ps I i js zs ss slots ts
    ==> let ev = lh_eval k w r in
        (!q ys. lh_written_case k v r d zs i js q ys ==>
           lh_field_tuple k slots ys IN lh_choices k ev d slots /\
           lh_match_given k slots (lh_field_tuple k slots ys) ys /\
           q = lh_index_at ev (lh_extend_tuple k d (lh_field_tuple k slots ys)) i ts) /\
        (!x ys. x IN lh_choices k ev d slots ==>
          (lh_actual_fields k ev d slots 0 x (code o lh_port_target k ev d slots 0 x) ys <=>
           lh_match_given k slots x ys /\
           lh_written_case k v r d zs i js (lh_index_at ev (lh_extend_tuple k d x) i ts) ys))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_WRITTEN_CASE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`zs:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `v:lh_symbol->A list->A`;`e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;
    `cap:num`;`fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`i:num`;
    `js:lh_term list`;`ss:lh_shape list`;`slots:lh_slot list`;`ts:lh_term list`;
    `d:num->A`;`code:num#A list->A`] LH_DIRECT_ROW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `u:num->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `lh_choices (k:num->A->bool) (lh_eval k w r) d slots =
                  lh_choices k (lh_eval k v r) d slots` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`slots:lh_slot list`;`lh_vocab e`;`r:num->num`;`k:num->A->bool`;
         `w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`] LH_REBASE_SLOTS) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[LH_TRACE_READS; LH_DERIVATION_SUPPORT; LH_PREPARED;
        LH_REGISTER_LAWS; LH_REGISTER]; MESON_TAC[]]; ALL_TAC] THEN
    MP_TAC(ISPECL [`zs:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
      `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`lh_derives e m r cap`;
      `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`ps:lh_entry list`;`ps:lh_entry list`;
      `I:num->num`;`i:num`;`js:lh_term list`;`ss:lh_shape list`;`slots:lh_slot list`;
      `ts:lh_term list`;`d:num->A`;`ys:A list`;`u:num->A`] LH_WRITTEN_CHOICES) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `lh_match_given (k:num->A->bool) slots x ys` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `lh_field_tuple (k:num->A->bool) slots ys = x` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_MATCH_TUPLE]; ASM_MESON_TAC[]]]);;
