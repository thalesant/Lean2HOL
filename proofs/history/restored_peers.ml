let LH_NEW_INSTANCE = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs history limit
     caller bound g ceil z n l peers tys rows us args ls bodies.
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    let env = lh_record_out e a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\ lh_block_restored k w e a m fs ks hits wide vs /\
    ~MEM lh_templates env /\ lh_ctor_data k caller env /\ lh_agrees (lh_vocab env) pub caller /\
    MEM (lh_peers n l peers tys rows) packs /\
    (?i js x t. lh_peer_at env bound g ceil n l vs peers bodies i us args ls js /\
       lh_supplied_prefix k caller env bound g ceil z (EL i peers) us (lh_recur_args args ls js x) t)
    ==> lh_peer_instance k caller env bound g ceil z n l vs peers bodies us args ls`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let e = `e:lh_item list` and a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let pack = [`n:num`;`l:lh_level`;`peers:num list`;`tys:((lh_entry list)#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] in
  let inputs = [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    e;`w:lh_symbol->A list->A`;a] @ tx in
  let lim = `limit:num` and caller = `caller:lh_symbol->A list->A` in
  let actual = [`bound:num`;`g:num->num`;`ceil:num`;`z:num->A`;`us:lh_level list`;
    `args:lh_term list`;`ls:lh_term list`;`bodies:lh_term list`] in
  MP_TAC(ISPECL ([hd inputs;caller;lim;e;a] @ tx @ pack @ actual) LH_PEER_BACKING) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_LIVE];
    DISCH_THEN(X_CHOOSE_THEN `s:num->num` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> STRIP_ASSUME_TAC
    (MATCH_MP LH_INSTALL_SPLIT (MATCH_MP LH_BACKED_INSTALL (CONJ th p))))) THEN
  SUBGOAL_THEN `m <= n:num` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM ALL_MEM]) THEN
    DISCH_THEN(MP_TAC o SPEC `lh_peers n l peers tys rows`) THEN
    ASM_REWRITE_TAC[LH_PACK_OK] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [e;a;`s:num->num`;`m:num`;`n:num`] LH_SELECT_RESTRICT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  FIRST_ASSUM(MP_TAC o SPEC `lh_select_levels e a (list_of_seq s n)` o
    GEN_REWRITE_RULE I [LH_BLOCK_RESTORED]) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:lh_instance->num->num`
      (X_CHOOSE_THEN `roots:lh_family list` (X_CHOOSE_THEN `bundles:(lh_family list)list` STRIP_ASSUME_TAC))))] THEN
  MP_TAC(ISPECL (inputs @ [`s:num->num`] @ pack @ [`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`history:(lh_tx#lh_item list#(lh_item list)list)list`;lim;caller] @ actual)
    LH_SELECTED_INSTANCE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let LH_RESTORED_PEERS = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs history limit.
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    let env = lh_record_out e a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\ lh_block_restored k w e a m fs ks hits wide vs
    ==> lh_ctor_data k pub env /\ lh_agrees (lh_vocab e) w pub /\
        !caller bound g ceil. lh_agrees (lh_vocab env) pub caller ==>
          lh_installed_peers k caller env bound g ceil`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let e = `e:lh_item list` and a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let inputs = [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    e;`w:lh_symbol->A list->A`;a] @ tx in
  let lim = `limit:num` in
  MP_TAC(ISPECL (inputs @ [lim]) LH_RESTORED_CTORS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_ctor_data (k:num->A->bool) caller (lh_record_out e a) /\
    lh_register e /\ ~MEM lh_templates (lh_record_out e a) /\
    lh_installed_peers k caller e bound g ceil` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_MESON_TAC[LH_LIVE; LH_PREPARED]; ASM_MESON_TAC[LH_PREPARED; LH_REGISTER];
      SUBGOAL_THEN `lh_agrees (lh_vocab e) (w:lh_symbol->A list->A) caller` ASSUME_TAC THENL
       [FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_AGREES_SMALLER) THEN ASM_MESON_TAC[LH_AGREES];
        ASM_MESON_TAC[LH_PRIOR_USES]]]; ALL_TAC] THEN
  REWRITE_TAC[LH_PEER_INSTANCES] THEN
  let actual = [`caller:lh_symbol->A list->A`;`bound:num`;`g:num->num`;`ceil:num`;`z:num->A`] in
  let shared = [`us:lh_level list`;`args:lh_term list`;`ls:lh_term list`] in
  let group = [`n:num`;`l:lh_level`;`views:lh_view list`;`peers:num list`;`bodies:lh_term list`] in
  MAP_EVERY X_GEN_TAC ([`z:num->A`] @ group @ shared) THEN DISCH_TAC THEN
  ASM_CASES_TAC `MEM (lh_group n l views peers bodies) e` THENL
   [MATCH_MP_TAC LH_PRIOR_INSTANCE THEN EXISTS_TAC e THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL ([lim;e;a] @ tx @ group) LH_BLOCK_GROUP_MEMBER) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_PEER_AT];
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `tys:(lh_entry list#lh_term)list`
      (X_CHOOSE_THEN `rows:(num#num#num#lh_shape list#lh_term)list` ASSUME_TAC)))] THEN
  MP_TAC(ISPECL (inputs @ [`history:(lh_tx#lh_item list#(lh_item list)list)list`;lim] @ actual @
    [`n:num`;`l:lh_level`;`peers:num list`;`tys:(lh_entry list#lh_term)list`;
     `rows:(num#num#num#lh_shape list#lh_term)list`] @ shared @ [`bodies:lh_term list`]) LH_NEW_INSTANCE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
