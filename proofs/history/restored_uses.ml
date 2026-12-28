let LH_BLOCK_ROLES = prove
 (`!limit e a m fs ks hits wide vs packs.
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs
    ==> !op c. MEM (lh_roleof op c) (lh_record_out e a) <=> MEM (lh_roleof op c) e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> ASSUME_TAC(CONJUNCT1
    (MATCH_MP LH_INSTALL_SPLIT (MATCH_MP LH_BACKED_INSTALL (CONJ th p)))))) THEN
  REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `~MEM (lh_roleof op c) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_SKELETON_ITEMS; distinctness "lh_item";
      LH_MEM_FLAT] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `p:lh_pack` THEN
    MP_TAC(ISPEC `p:lh_pack` (cases "lh_pack")) THEN
    DISCH_THEN(REPEAT_TCL CHOOSE_THEN SUBST1_TAC) THEN
    REWRITE_TAC[LH_PUBLISH; MEM_APPEND; LH_STORED_SIGS; MEM_MAP; MEM; distinctness "lh_item"];
    ASM_MESON_TAC[LH_RECORD_ITEMS; distinctness "lh_item"]]);;

let LH_RESTORED_USES = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs history limit.
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    let env = lh_record_out e a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\ lh_block_restored k w e a m fs ks hits wide vs
    ==> lh_prepared env /\ lh_indexed env /\ lh_same_keys e env /\
        lh_agrees (lh_vocab e) w pub /\ lh_ctor_data k pub env /\ lh_prior_uses k pub env`,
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
  MP_TAC(ISPECL (inputs @ [`history:(lh_tx#lh_item list#(lh_item list)list)list`;lim])
    LH_RESTORED_PEERS) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL ([lim;e;a] @ tx) LH_BLOCK_ROLES) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  SUBGOAL_THEN `lh_bound_names e /\ ~MEM lh_templates (lh_record_out e a)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE; LH_PREPARED; LH_REGISTER]; ALL_TAC] THEN
  REWRITE_TAC[LH_PRIOR_USES] THEN REPEAT GEN_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`m':num`;`r:num->num`;`cap:num`] o GEN_REWRITE_RULE I [LH_PRIOR_USES]) THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_OLD_PRIMITIVES THEN MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;e] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
    GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LH_OLD_QUOT THEN EXISTS_TAC e THEN REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_AGREES_SMALLER) THEN ASM_MESON_TAC[LH_AGREES]]]);;
