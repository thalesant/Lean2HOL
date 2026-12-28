let LH_PRIOR_INSTANCE = prove
 (`!k:num->A->bool w e out m r cap u n l vs peers bodies us ps ls.
    lh_register e /\ lh_indexed e /\ lh_same_keys e out /\ ~MEM lh_templates out /\
    lh_installed_peers k w e m r cap /\ MEM (lh_group n l vs peers bodies) e /\
    (?i js z t. lh_peer_at out m r cap n l vs peers bodies i us ps ls js /\
        lh_supplied_prefix k w out m r cap u (EL i peers) us (lh_recur_args ps ls js z) t)
    ==> lh_peer_instance k w out m r cap u n l vs peers bodies us ps ls`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[LH_PEER_INSTANCE; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `!i us ps ls js.
      lh_peer_at out m r cap n l vs peers bodies i us ps ls js
      ==> lh_peer_at e m r cap n l vs peers bodies i us ps ls js`
    (LABEL_TAC "peer") THENL [REWRITE_TAC[LH_PEER_AT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ASSUME `lh_installed_peers (k:num->A->bool) w e m r cap`) THEN
  REWRITE_TAC[LH_INSTALLED_PEERS; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(LABEL_TAC "old") THEN
  REMOVE_THEN "old" (MP_TAC o SPECL [`u:num->A`;`n:num`;`l:lh_level`;
    `vs:lh_view list`;`peers:num list`;`bodies:lh_term list`;`us:lh_level list`;
    `ps:lh_term list`;`ls:lh_term list`]) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `js:lh_term list`
      (X_CHOOSE_THEN `z:lh_term` (X_CHOOSE_THEN `t:lh_term` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`i:num`;`js:lh_term list`;`z:lh_term`;`t:lh_term`] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; MATCH_MP_TAC LH_OLD_SUPPLIES THEN
      EXISTS_TAC `out:lh_item list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_PEER_NAMES_AT]];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "major") (LABEL_TAC "row")))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "major" (MP_TAC o SPECL [`i:num`;`js:lh_term list`;`z:lh_term`;
       `ra:lh_term list`;`t:lh_term`]) THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]; MATCH_MP_TAC LH_OLD_SUPPLIES THEN
      EXISTS_TAC `out:lh_item list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_PEER_NAMES_AT]];
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REMOVE_THEN "row" (MP_TAC o SPECL [`i:num`;`js:lh_term list`;`j:num`;`a:lh_view`;
      `c:lh_ctor`;`s:num->lh_level`;`vs':lh_level list`;`qs:lh_term list`;`xs:lh_term list`;
      `z':lh_term`;`carrier:lh_term`;`ca:lh_term list`;`t:lh_term`;`idx:num`]) THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[]; MATCH_MP_TAC LH_OLD_SUPPLIES THEN
      EXISTS_TAC `out:lh_item list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_ROW_NAMED; LH_PEER_AT]]]);;

let LH_BLOCK_GROUP_MEMBER = prove
 (`!limit e a m fs ks hits wide vs packs n l views peers bodies.
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_group n l views peers bodies) (lh_record_out e a) /\
    ~MEM (lh_group n l views peers bodies) e
    ==> views = vs /\ ?tys rows. MEM (lh_peers n l peers tys rows) packs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> ASSUME_TAC(CONJUNCT1(MATCH_MP LH_INSTALL_SPLIT
    (MATCH_MP LH_BACKED_INSTALL (CONJ th p)))))) THEN
  SUBGOAL_THEN `MEM (lh_group n l views peers bodies) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))` MP_TAC THENL
   [MATCH_MP_TAC LH_RECORD_ITEMS THEN MAP_EVERY EXISTS_TAC [`limit:num`;`e:lh_item list`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_OUT_CONTRIBUTION; MEM_APPEND]) THEN
    ASM_REWRITE_TAC[distinctness "lh_item"] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_SKELETON_ITEMS; distinctness "lh_item";
      LH_MEM_FLAT] THEN DISCH_THEN(X_CHOOSE_THEN `p:lh_pack` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPEC `p:lh_pack` (cases "lh_pack")) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [LH_PUBLISH]) THEN
  REWRITE_TAC[MEM_APPEND; LH_STORED_SIGS; MEM_MAP; distinctness "lh_item";
    MEM; injectivity "lh_item"] THEN ASM_MESON_TAC[]);;
