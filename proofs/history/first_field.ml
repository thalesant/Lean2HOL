let LH_WRITTEN_VIEW = new_definition
 `lh_written_view (k:num->A->bool) v r d n fields =
    if fields = [] then lh_tag k 17 []
    else lh_shade k n (lh_eval k v r d (@a. HD fields = lh_assume a))`;;

let LH_FIRST_INPUT = prove
 (`!k:num->A->bool w v e exp m r cap fs ps h a bs i js ds ts d code.
    oc_sizes k /\ lh_agrees (lh_vocab e) w v /\ lh_known e r (lh_derives e m r cap) /\
    lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap fs ps h /\ lh_fits k v r ps d /\
    lh_completes k v r m fs ps d code /\
    lh_input_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
                   fs ps h ps ps I a bs i js ds ts
    ==> lh_eval k v r d a = lh_branch_pi k (lh_eval k w r) d ds
         (\z. code (lh_index_at (lh_eval k w r) z i ts))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (lh_reads (lh_vocab e) r) ds /\ ALL (lh_reads (lh_vocab e) r) ts`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_INPUT_READS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`bs:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`ps:lh_entry list`;`ps:lh_entry list`;
    `I:num->num`;`a:lh_term`;`i:num`;`js:lh_term list`;`ds:lh_term list`;`ts:lh_term list`;
    `d:num->A`;`d:num->A`;`code:num#A list->A`] LH_INPUT_DOMAIN) THEN
  ASM_REWRITE_TAC[I_O_ID; LH_TRACK_START; LH_FULL_PARAMS; SUB_REFL; LE_REFL;
                  LH_SHIFTED; FUN_EQ_THM; o_THM; ADD_CLAUSES] THEN
  MP_TAC(ISPECL [`ds:lh_term list`;`lh_vocab e`;`r:num->num`;`k:num->A->bool`;
    `w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`] LH_BRANCH_BACK) THEN
  MP_TAC(ISPECL [`ts:lh_term list`;`lh_vocab e`;`r:num->num`;`k:num->A->bool`;
    `w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`] LH_REBASE_ARGS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let LH_FIRST_FIELD = prove
 (`!fields k:num->A->bool w v e exp m r cap fs ps h i js ss slots ts d code.
    oc_sizes k /\ lh_agrees (lh_vocab e) w v /\ lh_known e r (lh_derives e m r cap) /\
    lh_realization k w e m r cap /\ lh_realization k v e m r cap /\
    lh_realization k v exp m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k w r ps d /\ lh_fits k v r ps d /\ lh_completes k v r m fs ps d code /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
                   fs ps h ps ps I i js fields ss slots ts
    ==> lh_first_legal k (lh_eval k w r) d (lh_index_domain k w r d fs) slots /\
        (!n. lh_seen k (lh_eval k w r) d code n slots = lh_written_view k v r d n fields)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FIELD_TRACE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_FIRST_LEGAL; LH_SEEN; LH_SLOT_CASE; LH_WRITTEN_VIEW; HD; NOT_CONS_NIL;
    LH_ENTRY_INJ; MESON[SELECT_REFL] `!x:A. (@y. x = y) = x`] THENL
   [SUBGOAL_THEN `lh_eval (k:num->A->bool) v r d a = lh_eval k v r (d o I) b`
      ASSUME_TAC THENL [ASM_MESON_TAC[LH_DOMAIN_VALUE]; ALL_TAC] THEN
    SUBGOAL_THEN `lh_reads (lh_vocab e) r b` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_DOMAIN_READS]; ALL_TAC] THEN
    ASM_REWRITE_TAC[I_O_ID] THEN ASM_MESON_TAC[LH_EVAL_AGREE];
    CONJ_TAC THENL
     [MATCH_MP_TAC LH_ALONG_TRACE THEN ASM_MESON_TAC[LH_TRACK_START];
      GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC LH_FIRST_INPUT THEN ASM_MESON_TAC[]]]);;
