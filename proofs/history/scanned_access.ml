let LH_SCANNED_ACCESS = prove
 (`!l limit e m r cap fs ps h ks hits wide vs f c.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let T = lh_close (lh_fields c) (lh_sort_tm lh_zero) in
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\ lh_prepared sigs /\
    lh_check_families e m r cap fs ps h /\ lh_expansion e m r cap fs ps h ks hits wide vs /\
    MEM f (APPEND fs (lh_concat_map (lh_bundle ps) ks)) /\ MEM c (lh_ctors f)
    ==> lh_scope (LENGTH ps) T /\ lh_uscope m T /\ lh_reads (lh_vocab sigs) r T`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; MEM_APPEND; LH_MEM_FLAT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ROOT_FIELD_ACCESS) THEN
    MAP_EVERY EXISTS_TAC [`cap:num`;`h:lh_level`;`f:lh_family`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `x:lh_instance` (cases "lh_instance")) THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:lh_family list` (X_CHOOSE_THEN `us:lh_level list`
    (X_CHOOSE_THEN `qs:lh_term list` SUBST_ALL_TAC))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:lh_family` STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MEM_MAP] o
    GEN_REWRITE_RULE RAND_CONV [LH_BUNDLE]) THEN
  UNDISCH_TAC `MEM (c:lh_ctor) (lh_ctors f)` THEN
  REWRITE_TAC[ASSUME `f = lh_special ps us qs g`; LH_SPECIAL; LH_CTORS; MEM_MAP] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:lh_ctor` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  ABBREV_TAC `sigs = APPEND e (lh_permit r (lh_headers m fs))` THEN
  SUBGOAL_THEN `lh_copy_guards e sigs m r cap ps h (lh_nested gs us qs)` ASSUME_TAC THENL
   [EXPAND_TAC "sigs" THEN FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [REWRITE_RULE[GSYM ALL_MEM; LET_DEF; LET_END_DEF] LH_EXPANSION]) THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SPECIAL_FIELD_ACCESS) THEN
  MAP_EVERY EXISTS_TAC [`cap:num`;`g:lh_family`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[GSYM ALL_MEM; LET_DEF; LET_END_DEF] LH_COPY_GUARDS]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[];
    MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
      `sigs:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`ps:lh_entry list`;`h:lh_level`;
      `gs:lh_family list`;`us:lh_level list`;`qs:lh_term list`;`g:lh_family`;`a:lh_ctor`]
      LH_COPY_CTOR_DECL) THEN ONCE_REWRITE_TAC[GSYM (ASSUME `e = lh_record_run [] l`)] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [EXPAND_TAC "sigs" THEN ASM_MESON_TAC[LH_HEADER_PERSISTENCE; LH_CHECK_FAMILIES];
      ASM_MESON_TAC[LH_PREPARED; LH_REGISTER]];
    SUBGOAL_THEN `lh_block_sources e` MP_TAC THENL
     [ASM_MESON_TAC[LH_SOURCES_PROGRAM; LH_SOURCES_EMPTY]; ALL_TAC] THEN
    REWRITE_TAC[LH_BLOCK_SOURCES] THEN DISCH_THEN(MP_TAC o SPEC `g:lh_family`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[LH_LISTED]; STRIP_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
    ASM_MESON_TAC[LH_OWNER_BODY_SCOPE]]);;

let LH_ROW_ACCESS = prove
 (`!l limit e m r cap fs ks hits wide vs packs out q roots bundles i z j.
    let ps = lh_pars (HD fs) and sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let ds = lh_fields (lh_row_ctor vs z) in
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\ lh_prepared sigs /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ lh_row_at vs i z j
    ==> !n t. n < LENGTH ds /\ EL n ds = lh_assume t
        ==> lh_scope (n + LENGTH ps) t /\ lh_uscope m t /\ lh_reads (lh_vocab sigs) r t`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ROW_BOUNDS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_ROW_AT]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  REWRITE_TAC[LH_ROW_CTOR; ASSUME `EL z (lh_rows vs) = i,j`; FST; SND] THEN
  let args = [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `lh_pars (HD fs)`;`lh_height (HD fs)`;`ks:lh_instance list`;
    `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`] in
  let a = `lh_spec (EL i vs)` and c = `EL j (lh_ctors (lh_spec (EL i vs)))` in
  MP_TAC(SPECL (args @ [`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`i:num`]) LH_ROW_EXPANSION) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[LH_CHECK_FAMILIES]; STRIP_TAC] THEN
  MP_TAC(SPECL ([`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`] @ args @ [a;c])
    LH_SCANNED_ACCESS) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SIMP_TAC[MEM_EL];
    STRIP_TAC] THEN
  MP_TAC(SPECL (args @ [a;c]) LH_SCANNED_BINDERS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_MESON_TAC[LH_SOURCES_PROGRAM; LH_SOURCES_EMPTY; MEM_EL]; DISCH_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_FIELD_SLOT THEN EXISTS_TAC `lh_fields (EL j
    (lh_ctors (lh_spec (EL i vs))))` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
