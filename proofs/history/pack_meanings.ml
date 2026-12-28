let LH_PACK_COPIED_MEANING = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i j y l limit rho.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let a = EL i vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\
    list_of_seq rho m = list_of_seq r m /\ i < LENGTH wide /\ LENGTH fs <= i /\
    j < LENGTH (lh_ctors (EL i wide)) /\ j < LENGTH (lh_ctors (lh_owner a))
    ==> MAP (lh_leval rho) (lh_levels a) = MAP (lh_leval r) (lh_levels a) /\
        MAP (lh_eval k y rho d) (lh_fixed_args a) = MAP (lh_eval k y r d) (lh_fixed_args a) /\
        lh_ctor_meaning k y rho d (EL j (lh_ctors (lh_spec a))) =
        lh_ctor_meaning k u r d (EL j (lh_ctors (EL i wide)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  use (ISPECL base LH_ROOT_LIVE) THEN use (ISPECL ren LH_COMPARISON_LIVE) THEN
  use (ISPECL args LH_COMPARISON_INPUTS) THEN
  SUBGOAL_THEN `lh_block_sources e` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_SOURCES_PROGRAM; LH_SOURCES_EMPTY]; ALL_TAC] THEN
  MP_TAC(ISPECL (args @ [`i:num`]) LH_COPY_MEANINGS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[LH_CTOR_MEANINGS] THEN
  DISCH_THEN(MP_TAC o AP_TERM `EL j:((num->A)#(A list->A list->bool))list->(num->A)#(A list->A list->bool)`) THEN
  ASM_SIMP_TAC[EL_MAP] THEN DISCH_THEN(fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  ABBREV_TAC `sigs = APPEND e (lh_permit r (lh_headers m fs))` THEN
  SUBGOAL_THEN `i < LENGTH (vs:lh_view list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_WIDE_ORDER; LENGTH_MAP]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> FIRST_ASSUM(fun a ->
    ASSUME_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] (MATCH_MP LH_COPY_SPEC (CONJ th (CONJ p a))))))) THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`i:num`] LH_COPY_MATCH) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_CHECK_FAMILIES]; ALL_TAC] THEN
  REWRITE_TAC[LH_ADDRESS; PAIR_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`u:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
    `sigs:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`ps:lh_entry list`;`h:lh_level`;
    `gs:lh_family list`;`us:lh_level list`;`qs:lh_term list`;`f:lh_family`;`j:num`;`d:num->A`;`rho:num->num`]
      (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PACK_COPY)) THEN
  ONCE_REWRITE_TAC[GSYM (ASSUME `e = lh_record_run [] l`)] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [EXPAND_TAC "sigs" THEN MATCH_MP_TAC LH_HEADER_PERSISTENCE THEN ASM_MESON_TAC[LH_CHECK_FAMILIES];
      EXPAND_TAC "sigs" THEN REWRITE_TAC[LH_VOCAB_APPEND];
      ASM_MESON_TAC[LH_AGREES];
      ASM_MESON_TAC[LH_LIVE_AGREE];
      EXPAND_TAC "sigs" THEN FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
       [REWRITE_RULE[GSYM ALL_MEM; LET_DEF; LET_END_DEF] LH_EXPANSION]) THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    SUBGOAL_THEN `j < LENGTH (lh_ctors f)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LH_SPECIAL; LH_CTORS; EL_MAP]]);;

let LH_PACK_ORIGINAL_MEANING = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i j y rho.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let a = EL i vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\
    list_of_seq rho m = list_of_seq r m /\ i < LENGTH fs /\
    j < LENGTH (lh_ctors (EL i wide)) /\ j < LENGTH (lh_ctors (lh_owner a))
    ==> MAP (lh_leval rho) (lh_levels a) = MAP (lh_leval r) (lh_levels a) /\
        MAP (lh_eval k y rho d) (lh_fixed_args a) = MAP (lh_eval k y r d) (lh_fixed_args a) /\
        lh_ctor_meaning k y rho d (EL j (lh_ctors (lh_spec a))) =
        lh_ctor_meaning k u r d (EL j (lh_ctors (EL i wide)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL (args @ [`i:num`;`y:lh_symbol->A list->A`]) LH_LATER_MEANINGS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p ->
    STRIP_ASSUME_TAC(REWRITE_RULE[LH_ORIGINAL_VIEW] (MATCH_MP LH_ROOT_VIEW (CONJ th p))))) THEN
  SUBGOAL_THEN `j < LENGTH (lh_ctors (EL i fs))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_OWNER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `rho:num->num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`lh_pars (HD fs)`;`lh_height (HD fs)`;
    `EL i (fs:lh_family list)`;`d:num->A`;`d:num->A`] LH_MEANINGS_AT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MEM_EL]; ALL_TAC] THEN
  REWRITE_TAC[LH_CTOR_MEANINGS] THEN
  let get th = MP_TAC(AP_TERM `EL j:((num->A)#(A list->A list->bool))list->(num->A)#(A list->A list->bool)` th) in
  DISCH_THEN(LABEL_TAC "levels") THEN DISCH_THEN get THEN REMOVE_THEN "levels" get THEN
  ASM_SIMP_TAC[EL_MAP; LH_SPEC; LH_LEVELS; LH_FIXED_ARGS; LH_FORMAL_KEY;
    LH_VARS; GSYM MAP_REVERSE; MAP_LIST_OF_SEQ; o_DEF; LH_EVAL] THEN MESON_TAC[]);;

let LH_PACK_ROW_DATA = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y l limit rho.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\ list_of_seq rho m = list_of_seq r m
    ==> !z. z IN lh_row_range vs ==>
        let a = EL (lh_row_index vs z) vs in
        lh_row_index vs z < LENGTH wide /\ lh_row_tag vs z < LENGTH (lh_ctors (lh_owner a)) /\
        MAP (lh_leval rho) (lh_levels a) = MAP (lh_leval r) (lh_levels a) /\
        MAP (lh_eval k y rho d) (lh_fixed_args a) = MAP (lh_eval k y r d) (lh_fixed_args a) /\
        lh_ctor_meaning k y rho d (lh_row_ctor vs z) =
        lh_ctor_meaning k u r d (EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let inputs = args @ [`lh_row_index vs z`;`lh_row_tag vs z`;`y:lh_symbol->A list->A`] in
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_WIDE_ORDER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_SOURCE_VIEWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_ROW_RANGE_AT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ROW_BOUNDS) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> STRIP_ASSUME_TAC
    (MATCH_MP LH_WIDE_ROW (CONJ th p)))) THEN
  SUBGOAL_THEN `lh_row_tag vs z < LENGTH (lh_ctors (lh_owner (EL (lh_row_index vs z) vs)))`
    ASSUME_TAC THENL
   [MP_TAC(SPEC `EL (lh_row_index vs z) (vs:lh_view list)` LH_SOURCE_DIMENSIONS) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[MEM_EL; ALL_MEM]; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  let finish th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[LH_ROW_CTOR; GSYM LH_ROW_INDEX; GSYM LH_ROW_TAG] THEN ASM_MESON_TAC[] in
  ASM_CASES_TAC `lh_row_index vs z < LENGTH (fs:lh_family list)` THENL
   [finish (ISPECL (inputs @ [`rho:num->num`]) LH_PACK_ORIGINAL_MEANING);
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [NOT_LT]) THEN
    finish (ISPECL (inputs @ [`l:(lh_tx#lh_item list#(lh_item list)list)list`;
      `limit:num`;`rho:num->num`]) LH_PACK_COPIED_MEANING)]);;

let LH_WRITTEN_IFF = prove
 (`!k:num->A->bool u r d wide vs z p ys.
    let i = lh_row_index vs z and j = lh_row_tag vs z in
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ z IN lh_row_range vs
    ==> (lh_written_at k u r d wide vs p z ys <=>
         FST p = i /\ SND (lh_ctor_meaning k u r d (EL j (lh_ctors (EL i wide)))) (SND p) ys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_ROW_RANGE_AT) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> STRIP_ASSUME_TAC
    (MATCH_MP LH_WIDE_ROW (CONJ th p)))) THEN
  ASM_REWRITE_TAC[LH_WRITTEN_AT; LH_WRITTEN_CASE; LH_INDEX_AT; LH_CTOR_MEANING; SND] THEN
  EQ_TAC THEN STRIP_TAC THENL [ASM_REWRITE_TAC[FST; SND] THEN ASM_MESON_TAC[];
    EXISTS_TAC `u':num->A` THEN ASM_MESON_TAC[PAIR]]);;

let LH_PACK_ROW = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y l limit rho.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\ list_of_seq rho m = list_of_seq r m
    ==> !z p ys. z IN lh_row_range vs /\ lh_written_at k u r d wide vs p z ys ==>
        let a = EL (lh_row_index vs z) vs in
        MAP (lh_leval rho) (lh_levels a) = MAP (lh_leval r) (lh_levels a) /\
        MAP (lh_eval k y rho d) (lh_fixed_args a) = MAP (lh_eval k y r d) (lh_fixed_args a) /\
        SND (lh_ctor_meaning k y rho d (lh_row_ctor vs z)) (SND p) ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL (args @ [`y:lh_symbol->A list->A`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`rho:num->num`]) LH_PACK_ROW_DATA) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MP_TAC o SPEC `z:num`)] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_WIDE_ORDER) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WRITTEN_IFF]);;
