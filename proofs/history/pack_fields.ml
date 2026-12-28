let LH_PACK_FIELD_PATH = prove
 (`!k:num->A->bool w y e m r cap fs ks hits wide vs packs out q roots bundles xs d l limit rho i j.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\ list_of_seq rho m = list_of_seq r m /\
    i < LENGTH wide /\ j < LENGTH (lh_ctors (lh_owner (EL i vs)))
    ==> ?is. lh_class_path k y rho d (lh_fields (EL j (lh_ctors (lh_spec (EL i vs))))) is`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] LH_ROOT_LIVE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `sigs = APPEND e (lh_permit r (lh_headers m fs))` THEN
  SUBGOAL_THEN `i < LENGTH (vs:lh_view list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_WIDE_ORDER; LENGTH_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_agrees (lh_vocab e) (w:lh_symbol->A list->A) y` ASSUME_TAC THENL
   [EXPAND_TAC "sigs" THEN ASM_MESON_TAC[LH_AGREES; LH_VOCAB_APPEND; SUBSET]; ALL_TAC] THEN
  let walk z = MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;z;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `h:lh_level`;`r:num->num`;`\j:num. lh_star (k:num->A->bool)`;`xs:A list`;`d:num->A`]
    LH_PACK_PARAMETERS) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REWRITE_TAC[ASSUME `lh_pars (HD fs) = ps`] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[LH_LIVE]; ASM_REWRITE_TAC[] THEN DISCH_TAC] in
  walk `v:lh_symbol->A list->A` THEN walk `y:lh_symbol->A list->A` THEN
  ASM_CASES_TAC `i < LENGTH (fs:lh_family list)` THENL
   [FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p ->
      STRIP_ASSUME_TAC(REWRITE_RULE[LH_ORIGINAL_VIEW] (MATCH_MP LH_ROOT_VIEW (CONJ th p))))) THEN
    MP_TAC(ISPECL [`EL j (lh_ctors (EL i fs))`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
      `y:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
      `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`EL i (fs:lh_family list)`;
      `xs:A list`;`d:num->A`;`rho:num->num`;`d:num->A`] LH_CTOR_PATH) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [EXPAND_TAC "sigs" THEN ASM_MESON_TAC[MEM_EL; LH_OWNER];
      ASM_REWRITE_TAC[LH_SPEC] THEN MESON_TAC[]]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [NOT_LT]) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> FIRST_ASSUM(fun a ->
    ASSUME_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] (MATCH_MP LH_COPY_SPEC (CONJ th (CONJ p a))))))) THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`i:num`] LH_COPY_MATCH) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_CHECK_FAMILIES]; ALL_TAC] THEN
  REWRITE_TAC[LH_ADDRESS; PAIR_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `j < LENGTH (lh_ctors f)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_SPECIAL; LH_CTORS; EL_MAP] THEN MATCH_MP_TAC LH_COPY_FIELD_PATH THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`e:lh_item list`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`sigs:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`h:lh_level`;`gs:lh_family list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[LH_LIVE];
    EXPAND_TAC "sigs" THEN ASM_MESON_TAC[LH_HEADER_PERSISTENCE; LH_CHECK_FAMILIES];
    EXPAND_TAC "sigs" THEN REWRITE_TAC[LH_VOCAB_APPEND];
    ASM_MESON_TAC[LH_LIVE_AGREE];
    EXPAND_TAC "sigs" THEN FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [REWRITE_RULE[GSYM ALL_MEM; LET_DEF; LET_END_DEF] LH_EXPANSION]) THEN ASM_MESON_TAC[];
    MP_TAC(ISPECL [`ps:lh_entry list`;`k:num->A->bool`;`y:lh_symbol->A list->A`;`r:num->num`;
      `[]:lh_entry list`;`\j:num. lh_star (k:num->A->bool)`;`xs:A list`;`d:num->A`] LH_WALK_FITS) THEN
    ASM_REWRITE_TAC[APPEND; LH_FITS_EMPTY]]);;

let LH_PACK_FIELDS = prove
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
        let c = lh_row_ctor vs z in
        (?is. lh_class_path k y rho d (lh_fields c) is) /\
        (!p ys. lh_written_at k u r d wide vs p z ys <=>
             FST p = lh_row_index vs z /\ SND (lh_ctor_meaning k y rho d c) (SND p) ys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN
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
  CONJ_TAC THENL
   [MP_TAC(ISPECL ([`k:num->A->bool`;`w:lh_symbol->A list->A`;`y:lh_symbol->A list->A`] @ tl(tl args) @ [`l:(lh_tx#lh_item list#(lh_item list)list)list`;
       `limit:num`;`rho:num->num`;`lh_row_index vs z`;`lh_row_tag vs z`])
       LH_PACK_FIELD_PATH) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[LH_ROW_CTOR; LH_ROW_INDEX; LH_ROW_TAG]];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WRITTEN_IFF]]);;

let LH_PACK_RECOVER = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho l limit.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m
    ==> !j. j IN lh_row_range vs ==>
        let a = lh_row_ctor vs j in
        (?is. lh_class_path k y rho d (lh_fields a) is) /\
        (!ys endd. lh_walk_fields k y rho d (lh_fields a) ys endd ==>
          let z = lh_row_index vs j,MAP (lh_eval k y rho endd) (lh_results a) in
          lh_written_at k u r d wide vs z j ys /\
          ?s f. lh_applicable sys (s,f) /\ lh_row_number k s = j /\
                lh_shape_index k ev d (lh_row_index vs) result s = z /\
                lh_stored k ev d rows s f F = ys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  use (ISPECL args LH_RESTORED_APPLICABLE) THEN DISCH_THEN(LABEL_TAC "recover") THEN
  use (ISPECL (args @ [`y:lh_symbol->A list->A`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;
    `limit:num`;`rho:num->num`]) LH_PACK_FIELDS) THEN
  DISCH_THEN(LABEL_TAC "fields") THEN GEN_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "fields" (MP_TAC o SPEC `j:num`) THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "row"))] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REPEAT GEN_TAC THEN DISCH_TAC] THEN
  REMOVE_THEN "recover" (MP_TAC o SPECL
    [`lh_row_index vs j,MAP (lh_eval (k:num->A->bool) y rho endd) (lh_results (lh_row_ctor vs j))`;
     `j:num`;`ys:A list`]) THEN
  ASM_REWRITE_TAC[LH_CTOR_MEANING; FST; SND] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
  EXISTS_TAC `endd:num->A` THEN ASM_REWRITE_TAC[]);;
