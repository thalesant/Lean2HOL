let LH_ADDRESS_CALL = prove
 (`!k:num->A->bool u e m r cap fs ps h ks hits wide vs q roots bundles d i.
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ i < LENGTH wide /\
    (!gs us qs f. MEM (lh_nested gs us qs) ks /\ MEM f gs ==>
      lh_eval k u r d
        (lh_call (q (lh_nested gs us qs) (lh_name f)) (lh_formals m) (lh_vars (LENGTH ps) 0)) =
      lh_eval k u r d (lh_call (lh_name f) us qs))
    ==> let a = EL i vs in
        lh_eval k u r d (lh_call (lh_name (EL i wide)) (lh_formals m) (lh_vars (LENGTH ps) 0)) =
        lh_eval k u r d (lh_call (lh_name (lh_owner a)) (lh_levels a) (lh_fixed_args a))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`fs:lh_family list`;`m:num`;`ps:lh_entry list`;
    `lh_concat_map (lh_sibling_list q) ks`;`wide:lh_family list`;`vs:lh_view list`;`i:num`] LH_ORIGIN_AT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LH_RENAMING_ORDER; LH_FRONT_NAMES]; ASM_MESON_TAC[LH_ADDRESS_ORDER]];
    REWRITE_TAC[LH_ADDRESS; PAIR_EQ; LH_PRIVATE_AT] THEN
    COND_CASES_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let LH_COMPARISON_PUBLIC = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i ys.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k u r d wide (i,ys)
    ==> let v = lh_root_table k w e m r cap fs wide ps h vs in
        let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
        let code = lh_loaded_code k u r m wide xs d c and a = EL i vs in
        code (i,ys) = lh_run_args k
          (lh_eval k u r d (lh_call (lh_name (lh_owner a)) (lh_levels a) (lh_fixed_args a))) ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  MP_TAC(ISPECL (args @ [`xs:A list`;`d:num->A`]) LH_COMPARISON_INPUTS) THEN
  MP_TAC(ISPECL args LH_COMPARISON_LIVE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  FIRST_ASSUM(MP_TAC o SPECL [`i:num`;`ys:A list`] o GEN_REWRITE_RULE I [LH_COMPLETES]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`u:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;
    `ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `d:num->A`;`i:num`] LH_ADDRESS_CALL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL];
      ASM_MESON_TAC[LH_INDEX_DOMAIN; FST]; ASM_MESON_TAC[]];
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[LH_RUN_CALL; LH_FORMAL_KEY; LH_RUN_APPEND]]);;
