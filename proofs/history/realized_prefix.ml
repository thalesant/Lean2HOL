let LH_REALIZED_PREFIX = new_definition
 `lh_realized_prefix (k:num->A->bool) raw handler limit l <=>
    lh_prefix_ready k raw handler limit l /\ lh_all_prefix_facts k raw handler l`;;

let LH_REALIZED_EARLIER = prove
 (`!k:num->A->bool raw handler limit xs ys.
    lh_realized_prefix k raw handler limit (APPEND xs ys)
    ==> lh_realized_prefix k raw handler limit xs`,
  REWRITE_TAC[LH_REALIZED_PREFIX] THEN MESON_TAC[LH_READY_PREFIX; LH_FACTS_BEFORE]);;

let LH_REALIZED_HERE = prove
 (`!k:num->A->bool raw handler limit l.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l
    ==> oc_sizes k /\ lh_live k e w /\ lh_prepared e /\ lh_indexed e /\
        lh_ctor_data k w e /\ lh_prior_uses k w e`,
  REWRITE_TAC[LET_DEF;LET_END_DEF; LH_REALIZED_PREFIX] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_PREFIX_FACTS;LET_DEF;LET_END_DEF] o MATCH_MP LH_FACTS_HERE) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_PREFIX_READY; LH_LIVE]);;

let LH_REALIZED_ADVANCE = prove
 (`!k:num->A->bool raw handler limit l a.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let out = lh_record_out e a and v = lh_advance k raw handler e w a in
    lh_realized_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\
    (~lh_plain_record a ==> lh_extension_data k e w out v) /\
    lh_ctor_data k v out /\ lh_prior_uses k v out
    ==> lh_realized_prefix k raw handler limit (APPEND l [a])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_REALIZED_PREFIX] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
    REWRITE_TAC[LH_PREFIX_READY; LH_PROGRAM_APPEND; LH_PROGRAM; LH_FOLD_APPEND; LH_AX;
      LH_REMAINING_APPEND; LH_REMAINING] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_PREFIX_TABLE]) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC LH_FACTS_ADVANCE THEN
    REWRITE_TAC[LH_PREFIX_FACTS; LET_DEF;LET_END_DEF; LH_PREFIX_TABLE;LH_PROGRAM_APPEND;
      LH_RECORD_RUN;LH_FOLD_APPEND; LH_BUILD] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_PREFIX_TABLE]) THEN ASM_REWRITE_TAC[]]);;

let LH_HISTORY_ORDINARY = prove
 (`!k:num->A->bool raw handler limit l a.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\ lh_plain_record a
    ==> lh_realized_prefix k raw handler limit (APPEND l [a]) /\
        lh_agrees (lh_vocab e) w (lh_advance k raw handler e w a) /\
        lh_static e (lh_record_out e a) /\ lh_same_keys e (lh_record_out e a)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_HERE)) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    `lh_record_run [] l`;`lh_prefix_table (k:num->A->bool) raw handler l`;
    `a:lh_tx#lh_item list#(lh_item list)list`;`lh_catalog`;`limit:num`] LH_PLAIN_MIXED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE]) THEN
  SUBGOAL_THEN `lh_static (lh_record_run [] l) (lh_record_out (lh_record_run [] l) a) /\
                lh_same_keys (lh_record_run [] l) (lh_record_out (lh_record_run [] l) a)`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_ORDINARY_STATIC; LH_KEYS_STEP; LH_RECORD_STEP]; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_ADVANCE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_STATIC_FACTS THEN
  MAP_EVERY EXISTS_TAC [`lh_record_run [] l`;`lh_prefix_table (k:num->A->bool) raw handler l`] THEN
  ASM_REWRITE_TAC[LH_OUT_CONTRIBUTION; LH_VOCAB_APPEND] THEN ASM_MESON_TAC[LH_OUT_CONTRIBUTION;LH_LIVE]);;
