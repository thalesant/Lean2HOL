let LH_PREDICATES_FROM_PREFIXES = prove
 (`!k:num->A->bool raw next limit l.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_all_prefix_facts k raw handler l
    ==> lh_earlier_predicates k raw handler l /\ lh_predicate_complete k w e`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPLICATE_TAC 4 GEN_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[WF_IND] (ISPEC
    `LENGTH:(lh_tx#lh_item list#(lh_item list)list)list->num` WF_MEASURE)) THEN
  REWRITE_TAC[MEASURE] THEN X_GEN_TAC `l:(lh_tx#lh_item list#(lh_item list)list)list` THEN
  DISCH_THEN(LABEL_TAC "prefix") THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_earlier_predicates (k:num->A->bool) raw (lh_with_roots k next) l`
    ASSUME_TAC THENL
   [REWRITE_TAC[LH_EARLIER_PREDICATES; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_READY_PREFIX) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_FACTS_BEFORE) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LH_PREFIX_FACTS;LET_DEF;LET_END_DEF] o
      MATCH_MP LH_FACTS_HERE o MATCH_MP LH_FACTS_BEFORE) THEN
    USE_THEN "prefix" (MP_TAC o SPEC `xs:(lh_tx#lh_item list#(lh_item list)list)list`) THEN
    ANTS_TAC THENL [REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LH_PREFIX_FACTS;LET_DEF;LET_END_DEF] o MATCH_MP LH_FACTS_HERE) THEN
    MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OBSERVED_HISTORY)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_PREFIX_PREDICATES) THEN
    EXISTS_TAC `limit:num` THEN ASM_REWRITE_TAC[]]);;

let LH_BLOCK_FROM_PREFIXES = prove
 (`!k:num->A->bool raw next limit history a m fs ks hits wide vs packs.
    let handler = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    let e = lh_record_run [] history and w = lh_prefix_table k raw handler history in
    let after = APPEND history [a] in
    let env = lh_record_run [] after and pub = lh_prefix_table k raw handler after in
    lh_prefix_ready k raw handler limit history /\ lh_all_prefix_facts k raw handler history /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a)
    ==> lh_predicate_complete k w e /\ lh_all_prefix_facts k raw handler after /\
        lh_block_restored k w e a m fs ks hits wide vs /\
        lh_prefix_ready k raw handler limit after /\ lh_live k env pub /\ lh_indexed env /\
        lh_agrees (lh_vocab e) w pub /\ lh_same_keys e env /\ lh_ctor_data k pub env /\
        lh_prior_uses k pub env /\ lh_extension_data k e w env pub /\
        (!caller n r cap. lh_agrees (lh_vocab env) pub caller ==>
          lh_installed_nodes k caller env env n r cap /\ lh_installed_peers k caller env n r cap)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_PREFIX_FACTS;LET_DEF;LET_END_DEF] o MATCH_MP LH_FACTS_HERE) THEN
  let params = [`k:num->A->bool`;`raw:lh_symbol->A`;
    `lh_with_ctors (k:num->A->bool) (lh_with_peers k raw next)`;`limit:num`;
    `history:(lh_tx#lh_item list#(lh_item list)list)list`] in
  MP_TAC(ISPECL params (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PREDICATES_FROM_PREFIXES)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL params (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OBSERVED_HISTORY)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_BLOCK)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC LH_FACTS_ADVANCE THEN REWRITE_TAC[LH_PREFIX_FACTS;LET_DEF;LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
