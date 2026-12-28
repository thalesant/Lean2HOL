(* Keep the previous predicate results at every strict prefix, including
   the one just used to install this block. *)
let LH_HISTORY_BLOCK = prove
 (`!k:num->A->bool raw next limit history a m fs ks hits wide vs packs.
    let handler = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    let e = lh_record_run [] history and w = lh_prefix_table k raw handler history in
    let after = APPEND history [a] in
    let env = lh_record_run [] after and pub = lh_prefix_table k raw handler after in
    lh_prefix_ready k raw handler limit history /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\
    lh_earlier_predicates k raw handler history /\
    lh_observed_prefix k raw (lh_with_ctors k (lh_with_peers k raw next)) history
    ==> lh_predicate_complete k w e /\ lh_earlier_predicates k raw handler after /\
        lh_block_restored k w e a m fs ks hits wide vs /\
        lh_prefix_ready k raw handler limit after /\ lh_live k env pub /\ lh_indexed env /\
        lh_agrees (lh_vocab e) w pub /\ lh_same_keys e env /\ lh_ctor_data k pub env /\
        lh_prior_uses k pub env /\ lh_extension_data k e w env pub /\
        (!caller n r cap. lh_agrees (lh_vocab env) pub caller ==>
          lh_installed_nodes k caller env env n r cap /\ lh_installed_peers k caller env n r cap)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A` and l = `history:(lh_tx#lh_item list#(lh_item list)list)list`
  and lim = `limit:num` and a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let next = `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  MP_TAC(ISPECL [k;raw;`lh_with_ctors (k:num->A->bool) (lh_with_peers k raw next)`;lim;l]
    LH_PREFIX_PREDICATES) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PREDICATE_ADVANCE) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL ([k;raw;`lh_with_ctors (k:num->A->bool) (lh_with_peers k raw next)`;lim;l;a] @ tx)
    LH_HISTORY_RESTORED) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL ([k;raw;next;lim;l;a] @ tx) LH_RESTORED_STEP) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
