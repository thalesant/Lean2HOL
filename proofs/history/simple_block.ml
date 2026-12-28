let LH_APPEND_BLOCK = prove
 (`!k:num->A->bool raw handler limit history a m fs ks hits wide vs packs.
    let e = lh_record_run [] history and w = lh_prefix_table k raw handler history in
    lh_prefix_ready k raw handler limit history /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_extension_data k e w (lh_record_out e a) (lh_advance k raw handler e w a)
    ==> lh_prefix_ready k raw handler limit (APPEND history [a]) /\
        lh_record_run [] (APPEND history [a]) = lh_record_out e a /\
        lh_prefix_table k raw handler (APPEND history [a]) = lh_advance k raw handler e w a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PREFIX_READY; LH_PREFIX_TABLE; LH_PROGRAM_APPEND;
    LH_PROGRAM; LH_FOLD_APPEND; LH_REMAINING_APPEND; LH_REMAINING; LH_AX; LH_BUILD; LH_RECORD_RUN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_RAW_TEST; distinctness "lh_tx"]);;

let LH_RESTORED_STEP = prove
 (`!k:num->A->bool raw next limit history a m fs ks hits wide vs packs.
    let handler = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    let e = lh_record_run [] history and w = lh_prefix_table k raw handler history in
    let after = APPEND history [a] in
    let env = lh_record_run [] after and pub = lh_prefix_table k raw handler after in
    lh_prefix_ready k raw handler limit history /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\ lh_block_restored k w e a m fs ks hits wide vs
    ==> lh_prefix_ready k raw handler limit after /\ lh_live k env pub /\ lh_indexed env /\
        lh_agrees (lh_vocab e) w pub /\ lh_same_keys e env /\ lh_ctor_data k pub env /\
        lh_prior_uses k pub env /\ lh_extension_data k e w env pub /\
        (!caller n r cap. lh_agrees (lh_vocab env) pub caller ==>
          lh_installed_nodes k caller env env n r cap /\ lh_installed_peers k caller env n r cap)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A` and l = `history:(lh_tx#lh_item list#(lh_item list)list)list`
  and lim = `limit:num` and a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let next = `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  MP_TAC(ISPECL ([k;raw;next;`lh_record_run [] history`;
    `lh_prefix_table (k:num->A->bool) raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) history`;a] @ tx @ [l;lim])
    LH_PUBLISH_RESTORED) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL ([k;raw;`lh_with_roots (k:num->A->bool) (lh_with_ctors k (lh_with_peers k raw next))`;
    lim;l;a] @ tx) LH_APPEND_BLOCK) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN SUBST1_TAC))] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_EXTENSION_DATA]);;

let LH_SIMPLE_BLOCK = prove
 (`!k:num->A->bool raw next limit history a m fs ks hits wide vs packs.
    let handler = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    let e = lh_record_run [] history and w = lh_prefix_table k raw handler history in
    let after = APPEND history [a] in
    let env = lh_record_run [] after and pub = lh_prefix_table k raw handler after in
    lh_prefix_ready k raw handler limit history /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\
    (!s. lh_backs e a s /\ lh_leval (lh_select_levels e a (list_of_seq s m)) (lh_height (HD fs)) = 0
         ==> ks = [])
    ==> lh_block_restored k w e a m fs ks hits wide vs /\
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
  MP_TAC(ISPECL ([k;raw;`lh_with_ctors (k:num->A->bool) (lh_with_peers k raw next)`;lim;l;a] @ tx)
    LH_SIMPLE_RESTORED) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL ([k;raw;next;lim;l;a] @ tx) LH_RESTORED_STEP) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
