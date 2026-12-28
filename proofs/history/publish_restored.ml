let LH_RESTORED_EXPORTS = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs history limit.
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    let env = lh_record_out e a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\ lh_block_restored k w e a m fs ks hits wide vs
    ==> !j r. lh_export env j /\ ~lh_export e j ==> lh_meets k pub r j`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let e = `e:lh_item list` and a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let inputs = [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    e;`w:lh_symbol->A list->A`;a] @ tx in
  let lim = `limit:num` in
  MAP_EVERY X_GEN_TAC [`req:lh_request`;`p:num->num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL ([lim;e;a] @ tx @ [`req:lh_request`]) LH_BLOCK_EXPORT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_LIVE];
    DISCH_THEN(X_CHOOSE_THEN `s:num->num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun pr -> STRIP_ASSUME_TAC
    (MATCH_MP LH_INSTALL_SPLIT (MATCH_MP LH_BACKED_INSTALL (CONJ th pr))))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LET_DEF; LET_END_DEF] o
      C MATCH_MP (ASSUME `lh_backs e a s`) o SPEC `s:num->num` o GEN_REWRITE_RULE I [LH_BLOCK_RESTORED]) THEN
    MP_TAC(ISPECL (inputs @ [e]) LH_PEERS_PRESERVE) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_LIVE; LH_FRESH; MEM_APPEND];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    (let newnext = list_mk_comb(`lh_with_peers:(num->A->bool)->(lh_symbol->A)->
      (lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A)->
      lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`,
      [hd inputs;el 1 inputs;el 2 inputs]) in
    let public = map (fun t -> if t = el 2 inputs then newnext else t) inputs in
    MP_TAC(ISPECL (public @ [`s:num->num`]) LH_BASE_SKELETON) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_AGREES];
      STRIP_TAC THEN MATCH_MP_TAC LH_LIVE_EXPORTS THEN
      EXISTS_TAC `APPEND e (lh_permit s (lh_skeleton m fs vs))` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);
    ALL_TAC] THEN
  SUBGOAL_THEN `m <= n:num` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM ALL_MEM]) THEN
    DISCH_THEN(MP_TAC o SPEC `lh_peers n l peers tys rows`) THEN
    ASM_REWRITE_TAC[LH_PACK_OK] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [e;a;`s:num->num`;`m:num`;`n:num`] LH_SELECT_RESTRICT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `lh_select_levels e a (list_of_seq s n)` o
    GEN_REWRITE_RULE I [LH_BLOCK_RESTORED]) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:lh_instance->num->num`
      (X_CHOOSE_THEN `roots:lh_family list` (X_CHOOSE_THEN `bundles:(lh_family list)list` STRIP_ASSUME_TAC))))] THEN
  MP_TAC(ISPECL (inputs @ [`s:num->num`;`n:num`;`l:lh_level`;`peers:num list`;
    `tys:(lh_entry list#lh_term)list`;`rows:(num#num#num#lh_shape list#lh_term)list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `i:num`;`history:(lh_tx#lh_item list#(lh_item list)list)list`;lim]) LH_PUBLISHED_PEER) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MP_TAC o SPEC `p:num->num` o el 3 o CONJUNCTS) THEN ASM_REWRITE_TAC[]]);;

let LH_PUBLISH_RESTORED = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs history limit.
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    let env = lh_record_out e a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\ lh_block_restored k w e a m fs ks hits wide vs
    ==> lh_extension_data k e w env pub /\ lh_live k env pub /\
        lh_indexed env /\ lh_same_keys e env /\ lh_ctor_data k pub env /\ lh_prior_uses k pub env /\
        (!caller m' r cap. lh_agrees (lh_vocab env) pub caller ==>
           lh_installed_nodes k caller env env m' r cap /\
           lh_installed_peers k caller env m' r cap)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let e = `e:lh_item list` and a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let inputs = [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    e;`w:lh_symbol->A list->A`;a] @ tx in
  let lim = `limit:num` in
  let use th = MP_TAC(ISPECL (inputs @ [`history:(lh_tx#lh_item list#(lh_item list)list)list`;lim])
      th) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  use LH_RESTORED_USES THEN use LH_RESTORED_EXPORTS THEN
  ABBREV_TAC `pub = lh_advance (k:num->A->bool) raw
    (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a` THEN
  ABBREV_TAC `env = lh_record_out e a` THEN
  SUBGOAL_THEN `lh_extension_data (k:num->A->bool) e w env pub` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_CTOR_EXTENSION THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC LH_EXTENSION_LIVE THEN MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;e] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [hd inputs;`pub:lh_symbol->A list->A`;`caller:lh_symbol->A list->A`;
        `env:lh_item list`;`m':num`;`r:num->num`;`cap:num`] LH_CTOR_USES) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; MESON_TAC[]];
      ASM_MESON_TAC[LH_PRIOR_USES]]]);;
