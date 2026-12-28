let LH_PREDICATE_INTROS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let pub = lh_public_code k u r d vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_block_sources e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ l = 0 /\
    (!z. D z /\ LENGTH fs <= FST z ==>
         lh_local_predicate k (SND z) (lh_owner_meanings k u r d (EL (FST z) vs)) (pub z))
    ==> !z j ys. D z /\ ~(FST z < LENGTH fs) /\ j IN lh_row_range vs /\
                 lh_written_at k u r d wide vs z j ys ==> lh_star k IN lh_el k (pub z)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; FORALL_PAIR_THM; FST; SND; GSYM NOT_LT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`;`js:A list`;`j:num`;`ys:A list`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_WIDE_ORDER) THEN
  SUBGOAL_THEN `i < LENGTH (wide:lh_family list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_INDEX_DOMAIN; FST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`;`i:num`] LH_COPY_MEANINGS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide (lh_pars (HD fs))
      (lh_height (HD fs)) vs ks q` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`;`js:A list`]) THEN
  ASM_REWRITE_TAC[LH_OWNER_MEANINGS] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`u:lh_symbol->A list->A`;`r:num->num`;
    `d:num->A`;`wide:lh_family list`;`vs:lh_view list`;`i:num`;`js:A list`;
    `lh_public_code (k:num->A->bool) u r d vs (i,js)`] LH_PREDICATE_ROWS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[LH_PRP_LAWS] THEN ASM_MESON_TAC[]);;
