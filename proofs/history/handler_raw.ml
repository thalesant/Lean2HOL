let LH_INITIAL_PREFIX_FACTS = prove
 (`!k:num->A->bool raw handler limit.
    oc_sizes k ==> lh_prefix_ready k raw handler limit [] /\ lh_all_prefix_facts k raw handler []`,
  REWRITE_TAC[LH_PREFIX_READY; LH_PROGRAM; LH_AX; LH_REMAINING; LH_ALL_PREFIX_FACTS;
    LH_PREFIX_FACTS; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[APPEND_EQ_NIL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_RECORD_RUN; LH_EMPTY_USES]);;

let LH_PEERS_RAW = prove
 (`!k:num->A->bool raw other next. lh_with_peers k raw next = lh_with_peers k other next`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:lh_item list`;`w:lh_symbol->A list->A`;`a:lh_tx#lh_item list#(lh_item list)list`] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_WITH_PEERS; LH_PEER_ENTRY; LH_PEER_VALUE; LET_DEF; LET_END_DEF; LH_ADVANCE] THEN
  MP_TAC(ISPEC `FST (a:lh_tx#lh_item list#(lh_item list)list)` (cases "lh_tx")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_DECIDE; distinctness "lh_tx"]);;
