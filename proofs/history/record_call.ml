let LH_RECORD_CALL = prove
 (`!k:num->A->bool limit e a m fs ks hits wide vs packs n l peers tys rows
       r cap y pub caller ans bound g ceil z us args ls bodies.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let env = lh_record_out e a and out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    let E = lh_eval k caller g z and start = \i. lh_star k in
    let prefix = APPEND (MAP E args) (MAP E ls) in
    oc_sizes k /\ lh_step_check lh_catalog limit e a /\ lh_backs e a r /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ MEM (lh_peers n l peers tys rows) packs /\
    lh_live k out y /\ lh_agrees (lh_vocab out) y pub /\ lh_agrees (lh_vocab env) pub caller /\
    lh_pack_ok out (APPEND e (lh_permit r (lh_headers m wide))) m r cap ps h wide vs
      (lh_peers n l peers tys rows) /\
    list_of_seq r n = MAP (lh_leval g) us /\
    lh_legal_peer_calls k y pub r ps vs l peers (lh_formals n) ans
    ==> !i js x t.
        lh_peer_at env bound g ceil n l vs peers bodies i us args ls js /\
        lh_supplied_prefix k caller env bound g ceil z (EL i peers) us (lh_recur_args args ls js x) t
        ==> LENGTH args = LENGTH ps /\ LENGTH args = lh_pcount vs /\ LENGTH ls = lh_width vs /\
            LENGTH us = n /\
            lh_walk_fields k y r start (lh_shared ps vs l) prefix (lh_row_values start prefix) /\
            E (lh_call (EL i peers) us (lh_recur_args args ls js x)) =
              ans (MAP E args) (MAP E ls) ((i,MAP E js),E x)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let e = `e:lh_item list` and a = `a:lh_tx#lh_item list#(lh_item list)list` and r = `r:num->num` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let pack = [`n:num`;`l:lh_level`;`peers:num list`;`tys:((lh_entry list)#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  use (ISPECL ([e;a;r] @ tx @ pack @ [`pub:lh_symbol->A list->A`;`caller:lh_symbol->A list->A`])
    LH_PACK_AGREEMENT) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> STRIP_ASSUME_TAC
    (REWRITE_RULE[LH_INSTALL; LET_DEF; LET_END_DEF] (MATCH_MP LH_BACKED_INSTALL (CONJ th p))))) THEN
  SUBGOAL_THEN `lh_pcount vs = LENGTH (lh_pars (HD fs))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_EXPANSION_PCOUNT; LH_CHECK_FAMILIES]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LH_ARGUMENTS] LH_PEER_AT]) THEN
  use (SPECL ([`limit:num`;e;a] @ tx @ pack @ [`i:num`]) LH_ISSUED_PEER) THEN
  let out = `APPEND e (lh_permit r (lh_skeleton m fs vs))` in
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;out;
    `APPEND e (lh_permit r (lh_headers m wide))`;`m:num`;`n:num`;r;`cap:num`;
    `lh_pars (HD fs)`;`lh_height (HD fs)`;`wide:lh_family list`;`vs:lh_view list`;
    `l:lh_level`;`peers:num list`;`tys:(lh_entry list#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`;`i:num`] LH_STORED_SHARED) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;out;r;`cap:num`;
    `lh_pars (HD fs)`;`vs:lh_view list`;`l:lh_level`;`i:num`;
    `EL i (tys:(lh_entry list#lh_term)list)`;`caller:lh_symbol->A list->A`;`g:num->num`;
    `z:num->A`;`us:lh_level list`;`args:lh_term list`;`ls:lh_term list`;`js:lh_term list`;
    `x:lh_term`;`t:lh_term`;`lh_record_out e a`;`bound:num`;`ceil:num`;`peers:num list`;
    `n:num`;`bodies:lh_term list`;`pub:lh_symbol->A list->A`;
    `ans:A list->A list->(num#A list)#A->A`] LH_SUPPLIED_PEER) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_AGREES];
    ASM_REWRITE_TAC[]]);;
