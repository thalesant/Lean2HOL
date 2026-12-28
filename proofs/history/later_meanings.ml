let LH_MEANINGS_STABLE = prove
 (`!k:num->A->bool v y e m r cap fs ps h f d.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) v y /\
    lh_check_families e m r cap fs ps h /\ MEM f fs
    ==> lh_ctor_meanings k v r d f = lh_ctor_meanings k y r d f`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_CTOR_MEANINGS] THEN MATCH_MP_TAC MAP_EQ THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]) THEN
  MATCH_MP_TAC LH_CTOR_STABLE THEN
  MAP_EVERY EXISTS_TAC [`APPEND e (lh_permit r (lh_headers m fs))`;`m:num`;`cap:num`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`f:lh_family`] THEN
  ASM_MESON_TAC[LH_FIELD_BINDERS]);;

let LH_LATER_MEANINGS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i y.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ i < LENGTH fs /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
    ==> lh_ctor_meanings k y r d (EL i fs) = lh_ctor_meanings k u r d (EL i wide)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  MP_TAC(ISPECL params LH_ROOT_LIVE) THEN
  MP_TAC(ISPECL (params @ [`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`]) LH_COMPARISON_LIVE) THEN
  MP_TAC(ISPECL ([`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] @ [`i:num`]) LH_ROOT_MEANINGS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_MEANINGS_STABLE) THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`fs:lh_family list`;
    `lh_pars (HD fs)`;`lh_height (HD fs)`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ASM_SIMP_TAC[MEM_EL] THEN ASM_MESON_TAC[LH_LIVE; LH_AGREES]);;
