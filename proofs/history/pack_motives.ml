let LH_PACK_FIBRES = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m
    ==> !i. i < LENGTH wide ==>
       let es = lh_indices (lh_spec (EL i vs)) in
       i < LENGTH vs /\ (?is. lh_class_path k y rho d es is) /\
       (!ix. lh_index_domain k w r d wide (i,ix) <=> ?z. lh_walk_fields k y rho d es ix z) /\
       (!ix. lh_index_domain k w r d wide (i,ix) ==>
           lh_public_code k y rho d vs (i,ix) = lh_public_code k u r d vs (i,ix) /\
           lh_public_code k u r d vs (i,ix) IN lh_class k (lh_leval r h))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  use (ISPECL params LH_PUBLIC_AT) THEN use (ISPECL params LH_COMPARISON_INPUTS) THEN
  use (ISPECL (fst(chop_list 16 params)) LH_COMPARISON_LIVE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`u:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;
    `h:lh_level`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`rho:num->num`;`i:num`] LH_PACK_COORDINATE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC LH_HEADER_SCOPE THEN ASM_MESON_TAC[LH_LIVE];
      ASM_MESON_TAC[LH_AGREES]; ASM_MESON_TAC[LH_CHECK_FAMILIES]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;`ps:lh_entry list`;
    `h:lh_level`;`rho:num->num`;`xs:A list`;`d:num->A`;`i:num`] LH_PACK_INDICES) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_AGREES; LH_VOCAB_APPEND; SUBSET];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let LH_PACK_MOTIVES = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho ls level.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    (!i. i < LENGTH vs ==>
       ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
           EL i ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_motive vs level i)))
    ==> !z x. lh_index_domain k w r d wide z /\ x IN lh_el k (lh_public_code k u r d vs z)
              ==> lh_motive_code k ls z x IN lh_class k (lh_leval rho level)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  REWRITE_TAC[FORALL_PAIR_THM; LH_MOTIVE_CODE; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`i:num`;`ix:A list`;`x:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (params @ [`y:lh_symbol->A list->A`;`rho:num->num`]) LH_PACK_FIBRES) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MP_TAC o SPEC `i:num`)] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_INDEX_DOMAIN; FST]; STRIP_TAC] THEN
  FIRST_ASSUM(fun th -> let p = SPEC `i:num` th in
    let w = MATCH_MP p (ASSUME `i < LENGTH (vs:lh_view list)`) in
    X_CHOOSE_THEN `p:A list` STRIP_ASSUME_TAC w) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`rho:num->num`;
    `d:num->A`;`vs:lh_view list`;`i:num`;`level:lh_level`;`p:A list`;`is:num list`;
    `lh_leval r (lh_height (HD fs))`;`EL i (ls:A list)`] LH_MOTIVE_ELIM) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
