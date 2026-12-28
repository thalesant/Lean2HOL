let LH_WRITTEN_RESULT = prove
 (`!k:num->A->bool u r d wide vs z q ys.
    let i = lh_row_index vs z and j = lh_row_tag vs z in
    let a = EL i vs in
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ ALL lh_source_view vs /\
    z IN lh_row_range vs /\ lh_written_at k u r d wide vs q z ys
    ==> i < LENGTH wide /\ j < LENGTH (lh_ctors (EL i wide)) /\
        j < LENGTH (lh_ctors (lh_owner a)) /\
        lh_cname (lh_row_ctor vs z) = lh_cname (EL j (lh_ctors (lh_owner a))) /\
        FST q = i /\
        SND (lh_ctor_meaning k u r d (EL j (lh_ctors (EL i wide)))) (SND q) ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_WRITTEN_AT; LH_WRITTEN_CASE; LH_INDEX_AT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_ROW_RANGE_AT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ROW_BOUNDS) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> STRIP_ASSUME_TAC
    (MATCH_MP LH_WIDE_ROW (CONJ th p)))) THEN
  MP_TAC(SPEC `EL (lh_row_index vs z) (vs:lh_view list)` LH_SOURCE_DIMENSIONS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[MEM_EL; ALL_MEM]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `lh_row_tag vs z`))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_CTOR_MEANING; FST; SND] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_REWRITE_TAC[LH_ROW_CTOR; GSYM LH_ROW_INDEX; GSYM LH_ROW_TAG];
    ASM_MESON_TAC[]]);;

let LH_WRITTEN_CALL = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y l limit.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\ lh_root_operations k w v y m r fs ps h
    ==> !z p ys. z IN lh_row_range vs /\ lh_written_at k u r d wide vs p z ys ==>
        let a = EL (lh_row_index vs z) vs in
        lh_run_args k (lh_eval k y r d
            (lh_call (lh_cname (lh_row_ctor vs z)) (lh_levels a) (lh_fixed_args a))) ys =
        lh_make k (lh_leval r h) (lh_public_code k u r d vs p) (lh_row_tag vs z) ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let inputs = args @ [`lh_row_index vs z`;`lh_row_tag vs z`;`y:lh_symbol->A list->A`] in
  let u = `lh_comparison_table (k:num->A->bool) w e m r cap fs wide
      (lh_pars (HD fs)) (lh_height (HD fs)) vs ks q` in
  MP_TAC(ISPECL [`k:num->A->bool`;u;`r:num->num`;`d:num->A`;`wide:lh_family list`;
    `vs:lh_view list`;`z:num`;`p:num#A list`;`ys:A list`] LH_WRITTEN_RESULT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_MESON_TAC[LH_WIDE_ORDER; LH_SOURCE_VIEWS]; STRIP_TAC] THEN
  let finish th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`SND (p:num#A list)`;`ys:A list`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM (ASSUME `FST (p:num#A list) = lh_row_index vs z`)] THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] in
  ASM_CASES_TAC `lh_row_index vs z < LENGTH (fs:lh_family list)` THENL
   [finish (ISPECL inputs LH_ORIGINAL_CALL);
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [NOT_LT]) THEN
    finish (ISPECL (inputs @ [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`])
      LH_COPIED_CALL)]);;
