let LH_BLOCK_PEER_SIG = prove
 (`!e m fs vs packs n l peers tys rows i j t.
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
    MEM (lh_peers n l peers tys rows) packs /\ i < LENGTH peers /\
    MEM (lh_sig (EL i peers) j t) (APPEND e (lh_block_items m fs vs packs))
    ==> j = n /\ t = lh_close (FST (EL i tys)) (SND (EL i tys))`,
  REWRITE_TAC[LH_FRESH; LH_BLOCK_ITEMS; APPEND_ASSOC; MEM_APPEND; LH_MEM_FLAT] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SUBGOAL_THEN `MEM (EL i peers) (lh_concat_map lh_peer_names packs)` MP_TAC THENL
   [REWRITE_TAC[LH_MEM_FLAT] THEN EXISTS_TAC `lh_peers n l peers tys rows` THEN
    ASM_SIMP_TAC[LH_PEER_NAMES; MEM_EL]; REWRITE_TAC[LH_MEM_FLAT] THEN DISCH_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 MP_TAC (DISJ_CASES_THEN2 MP_TAC
    (X_CHOOSE_THEN `p:lh_pack` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `p:lh_pack` (cases "lh_pack")) THEN
  DISCH_THEN(X_CHOOSE_THEN `n':num` (X_CHOOSE_THEN `l':lh_level`
    (X_CHOOSE_THEN `cs:num list` (X_CHOOSE_THEN `ts:(lh_entry list#lh_term)list`
      (X_CHOOSE_THEN `rs:(num#num#num#lh_shape list#lh_term)list` SUBST_ALL_TAC))))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE (RAND_CONV) [LH_PUBLISH]) THEN
  REWRITE_TAC[MEM_APPEND; MEM; distinctness "lh_item"; LH_STORED_SIGS; MEM_MAP;
    injectivity "lh_item"; LH_MEM_ENUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`packs:lh_pack list`;`lh_peers n l peers tys rows`;
    `lh_peers n' l' cs ts rs`;`i:num`;`h:num`] LH_PACK_POSITION) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PEER_NAMES; injectivity "lh_pack"] THEN ASM_MESON_TAC[]);;

let LH_ISSUED_PEER = prove
 (`!limit e a m fs ks hits wide vs packs n l peers tys rows i.
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_peers n l peers tys rows) packs /\ i < LENGTH vs
    ==> ~lh_named e (EL i peers) /\
        (!j t. MEM (lh_sig (EL i peers) j t) (lh_record_out e a)
               ==> j = n /\ t = lh_close (FST (EL i tys)) (SND (EL i tys)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> STRIP_ASSUME_TAC
    (MATCH_MP LH_INSTALL_SPLIT (MATCH_MP LH_BACKED_INSTALL (CONJ th p))))) THEN
  SUBGOAL_THEN `i < LENGTH (peers:num list)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM ALL_MEM]) THEN
    DISCH_THEN(MP_TAC o SPEC `lh_peers n l peers tys rows`) THEN
    ASM_REWRITE_TAC[LH_PACK_OK] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`e:lh_item list`;`m:num`;`fs:lh_family list`;`vs:lh_view list`;
      `packs:lh_pack list`;`lh_peers n l peers tys rows`;`i:num`] LH_PEER_FRESH) THEN
    ASM_REWRITE_TAC[LH_PEER_NAMES] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_BLOCK_PEER_SIG THEN MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;
    `fs:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`l:lh_level`;`peers:num list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[MEM_APPEND] THEN ASM_MESON_TAC[LH_RECORD_ITEMS; distinctness "lh_item"]);;

let LH_PEER_BACKING = prove
 (`!k:num->A->bool y limit e a m fs ks hits wide vs packs n l peers tys rows
       bound g cap z us args ls bodies.
    let env = lh_record_out e a in
    lh_prepared e /\ lh_indexed e /\ ~MEM lh_templates env /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_peers n l peers tys rows) packs /\
    (?i js x t. lh_peer_at env bound g cap n l vs peers bodies i us args ls js /\
      lh_supplied_prefix k y env bound g cap z (EL i peers) us (lh_recur_args args ls js x) t)
    ==> ?s. lh_backs e a s /\ list_of_seq s n = MAP (lh_leval g) us`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC) THEN
  ASM_REWRITE_TAC[LH_PEER_AT; LH_ARGUMENTS; LH_SUPPLIED_PREFIX; LH_DECL; LH_INSTANCE_OK] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`limit:num`;`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
     `m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
     `vs:lh_view list`;`packs:lh_pack list`;`n:num`;`l:lh_level`;`peers:num list`;
     `tys:(lh_entry list#lh_term)list`;`rows:(num#num#num#lh_shape list#lh_term)list`;`i:num`]
     LH_ISSUED_PEER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`limit:num`;`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `EL i (peers:num list)`;`MAP (lh_leval g) us`] LH_BACKING_KEY) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_OUT_CONTRIBUTION; MEM_APPEND]) THEN
    ASM_MESON_TAC[LH_PREPARED; LH_BOUND_NAMES; LH_NAMED];
    ASM_REWRITE_TAC[LENGTH_MAP] THEN MESON_TAC[]]);;
