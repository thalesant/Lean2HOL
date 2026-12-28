let LH_ONLY_ROW = prove
 (`!f vs z.
    MAP lh_outline [f] = MAP (lh_outline o lh_spec) vs /\
    LENGTH (lh_ctors f) <= 1 /\ z IN lh_row_range vs
    ==> lh_row_index vs z = 0 /\ lh_row_tag vs z = 0 /\ LENGTH (lh_ctors f) = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`[f:lh_family]`;`vs:lh_view list`;`lh_row_index vs z`;`z:num`;
    `lh_row_tag vs z`] LH_WIDE_ROW) THEN
  ASM_SIMP_TAC[LH_ROW_RANGE_AT; LENGTH] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_row_index vs z = 0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `lh_row_index vs z = 0`; EL; HD]) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let LH_SINGLE_WRITTEN = prove
 (`!k:num->A->bool u e m r rho cap h f vs d p z ys.
    let ps = lh_pars f and a = HD (lh_ctors f) in
    let exp = APPEND e (lh_permit rho (lh_headers m [f])) in
    lh_check_families e m r cap [f] ps h /\
    MAP lh_outline [f] = MAP (lh_outline o lh_spec) vs /\
    list_of_seq rho m = list_of_seq r m /\ lh_leval r h = 0 /\
    lh_large_elim exp m rho cap [f] h /\
    z IN lh_row_range vs /\ lh_written_at k u r d [f] vs p z ys
    ==> lh_row_at vs 0 z 0 /\
        lh_singleton_fields exp m rho cap ps (lh_results a) (lh_fields a) /\
        SND (lh_ctor_meaning k u rho d a) (SND p) ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_ctors f = [] \/
     ?c. lh_ctors f = [c] /\
       lh_singleton_fields (APPEND e (lh_permit rho (lh_headers m [f])))
        m rho cap (lh_pars f) (lh_results c) (lh_fields c)` (LABEL_TAC "cases") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_LARGE_ELIM]) THEN
    REWRITE_TAC[CONS_11] THEN ASM_MESON_TAC[LT_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_row_index vs z = 0 /\ lh_row_tag vs z = 0 /\ LENGTH (lh_ctors f) = 1`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC LH_ONLY_ROW THEN ASM_REWRITE_TAC[] THEN REMOVE_THEN "cases" STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REMOVE_THEN "cases" STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `LENGTH (lh_ctors f) = 1` THEN ASM_REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_ROW_RANGE_AT) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`u:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `[f:lh_family]`;`vs:lh_view list`;`z:num`;`p:num#A list`;`ys:A list`] LH_WRITTEN_IFF) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`u:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `rho:num->num`;`r:num->num`;`cap:num`;`[f:lh_family]`;`lh_pars f`;`h:lh_level`;
    `f:lh_family`;`d:num->A`;`d:num->A`] LH_MEANINGS_AT) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; MEM; LH_CTOR_MEANINGS; MAP; CONS_11; EL; HD] THEN
  MESON_TAC[]);;

let LH_LARGE_RECOVER = prove
 (`!k:num->A->bool u e m r rho cap h wide vs d p z ys t xs.
    let ps = lh_pars (HD wide) and exp = APPEND e (lh_permit rho (lh_headers m wide)) in
    oc_sizes k /\ lh_check_families e m r cap wide ps h /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\
    list_of_seq rho m = list_of_seq r m /\ lh_leval r h = 0 /\
    lh_large_elim exp m rho cap wide h /\
    lh_realization k u exp m rho cap /\ lh_fits k u rho ps d /\
    z IN lh_row_range vs /\ lh_written_at k u r d wide vs p z ys /\
    t IN lh_row_range vs /\ lh_written_at k u r d wide vs p t xs
    ==> z = t /\ ys = xs`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?f. wide = [f:lh_family]` (X_CHOOSE_THEN `f:lh_family` SUBST_ALL_TAC) THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_LARGE_ELIM]) THEN ASM_MESON_TAC[LT_REFL]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HD]) THEN
  let row a b = MP_TAC(ISPECL [`k:num->A->bool`;`u:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`rho:num->num`;`cap:num`;`h:lh_level`;`f:lh_family`;
    `vs:lh_view list`;`d:num->A`;`p:num#A list`;a;b] LH_SINGLE_WRITTEN) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[LH_CTOR_MEANING; SND] THEN STRIP_TAC] in
  row `z:num` `ys:A list` THEN row `t:num` `xs:A list` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_ROW_UNIQUE]; ALL_TAC] THEN
  MATCH_MP_TAC LH_SINGLETON_RECOVER THEN
  MAP_EVERY EXISTS_TAC [`lh_fields (HD (lh_ctors f))`;`k:num->A->bool`;
    `u:lh_symbol->A list->A`;`APPEND e (lh_permit rho (lh_headers m [f]))`;`m:num`;
    `rho:num->num`;`cap:num`;`lh_pars f`;`lh_results (HD (lh_ctors f))`;`d:num->A`] THEN
  ASM_MESON_TAC[]);;

let LH_COMPARISON_PACK = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d rho.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit rho (lh_headers m wide)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    list_of_seq rho m = list_of_seq r m
    ==> ps = lh_pars (HD wide) /\ lh_realization k u exp m rho cap /\ lh_fits k u rho ps d`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  use (ISPECL ren LH_COMPARISON_LIVE) THEN DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  use (ISPECL args LH_COMPARISON_INPUTS) THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`e:lh_item list`;`m:num`;`fs:lh_family list`;`ps:lh_entry list`;`ks:lh_instance list`;
      `hits:lh_hit list`;`wide:lh_family list`;`q:lh_instance->num->num`;`roots:lh_family list`;
      `bundles:(lh_family list)list`;`0`] LH_ROOT_MATCH) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[LH_CHECK_FAMILIES; LENGTH_EQ_NIL; LT_NZ];
      DISCH_THEN(MP_TAC o MATCH_MP LH_EXPAND_FRONT) THEN REWRITE_TAC[LH_FRONT; PAIR_EQ; EL] THEN
      EXPAND_TAC "ps" THEN MESON_TAC[]];
    MP_TAC(SPECL [`rho:num->num`;`r:num->num`;`m:num`;`wide:lh_family list`;`vs:lh_view list`]
      LH_SKELETON_TUPLE) THEN ASM_MESON_TAC[LH_LIVE];
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`u:lh_symbol->A list->A`;
      `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`h:lh_level`;
      `rho:num->num`;`\j:num. lh_star (k:num->A->bool)`;`xs:A list`;`d:num->A`] LH_PACK_PARAMETERS) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; ASSUME `lh_pars (HD fs) = ps`] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[LH_LIVE]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    MP_TAC(ISPECL [`ps:lh_entry list`;`k:num->A->bool`;`u:lh_symbol->A list->A`;`rho:num->num`;
      `[]:lh_entry list`;`\j:num. lh_star (k:num->A->bool)`;`xs:A list`;`d:num->A`] LH_WALK_FITS) THEN
    ASM_REWRITE_TAC[APPEND; LH_FITS_EMPTY]]);;

let LH_PACK_DISTINGUISHES = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d rho.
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
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z) /\
    list_of_seq rho m = list_of_seq r m /\
    lh_large_elim (APPEND e (lh_permit rho (lh_headers m wide))) m rho cap wide h
    ==> lh_distinguishes k ev d rows sys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  ASM_CASES_TAC `lh_leval r (lh_height (HD fs)) = 0` THENL
   [ALL_TAC; use (ISPECL args LH_RESTORED_CONNECTED) THEN
    DISCH_THEN(MATCH_MP_TAC o el 4 o CONJUNCTS) THEN ASM_ARITH_TAC] THEN
  use (ISPECL (args @ [`rho:num->num`]) LH_COMPARISON_PACK) THEN STRIP_TAC THEN
  use (ISPECL args LH_RESTORED_OUTPUT) THEN DISCH_THEN(LABEL_TAC "out") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_WIDE_ORDER) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  ABBREV_TAC `exp = APPEND e (lh_permit r (lh_headers m wide))` THEN
  ABBREV_TAC `pick = lh_pick_row e exp m r cap wide ps h vs` THEN
  ABBREV_TAC `rows = FST o lh_at_row vs pick` THEN
  ABBREV_TAC `result = SND o lh_at_row vs pick` THEN
  ABBREV_TAC `c = lh_descriptor_code (k:num->A->bool) w v e m r cap wide ps h vs d` THEN
  ABBREV_TAC `node = lh_compiled_node (k:num->A->bool) w e m r cap wide ps h vs d` THEN
  ABBREV_TAC `ev = lh_eval (k:num->A->bool) w r` THEN
  REWRITE_TAC[LH_DISTINGUISHES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let extract a b = USE_THEN "out" (MP_TAC o SPECL [a;b]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th ->
      MAP_EVERY ASSUME_TAC (map (fun i -> el i (CONJUNCTS th)) [1;2;3]))] in
  extract `s:A` `f:A->A` THEN extract `t:A` `g:A->A` THEN
  SUBGOAL_THEN `lh_shape_index (k:num->A->bool) ev d (lh_row_index vs) result t =
    lh_shape_index k ev d (lh_row_index vs) result s` ASSUME_TAC THENL
   [ASM_MESON_TAC[FST]; ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_LARGE_RECOVER) THEN
  MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`u:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`rho:num->num`;`cap:num`;`h:lh_level`;`wide:lh_family list`;
    `vs:lh_view list`;`d:num->A`;`lh_shape_index (k:num->A->bool) ev d (lh_row_index vs) result s`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[]);;
