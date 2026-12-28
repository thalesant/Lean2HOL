let LH_COMPARISON_INPUTS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) (lh_pars (HD fs)) xs d
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_root_table k w e m r cap fs wide ps h vs in
        let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
        let code = lh_loaded_code k u r m wide xs d c in
        lh_agrees (lh_vocab e) w u /\ lh_realization k u e m r cap /\
        lh_realization k u (APPEND e (lh_permit r (lh_headers m wide))) m r cap /\
        lh_fits k u r ps d /\ lh_completes k u r m wide ps d code /\
        (!i. code i IN lh_class k (lh_leval r h)) /\
        ALL (lh_hit_value k u r d (lh_formals m,LENGTH ps) q) hits`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  MP_TAC(ISPECL args LH_ROOT_LIVE) THEN
  MP_TAC(ISPECL (args @ [`q:lh_instance->num->num`;`roots:lh_family list`;
       `bundles:(lh_family list)list`]) LH_COMPARISON_LIVE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  SUBGOAL_THEN `lh_agrees (lh_vocab e) (w:lh_symbol->A list->A) u` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_AGREES_TRANS THEN EXISTS_TAC `v:lh_symbol->A list->A` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_AGREES; LH_VOCAB_APPEND; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_derives e m r cap (lh_ctx ps) /\ lh_prepared e /\
      lh_realization (k:num->A->bool) u e m r cap /\
      lh_realization k u (APPEND e (lh_permit r (lh_headers m wide))) m r cap /\
      ALL (lh_hit_value k u r d (lh_formals m,LENGTH ps) q) hits` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[LH_BLOCK_CONTEXT]; ASM_MESON_TAC[LH_LIVE]; ASM_MESON_TAC[LH_LIVE_AGREE; LH_LIVE];
      ASM_MESON_TAC[LH_LIVE]; ASM_MESON_TAC[]]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `lh_walk_fields (k:num->A->bool) u r (\j. lh_star k) ps xs d` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_WALK_AGREE THEN
    MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`cap:num`;`[]:lh_entry list`] THEN
    ASM_REWRITE_TAC[APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_fits (k:num->A->bool) w r ps d /\ lh_fits k u r ps d` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PARAMS_AGREE; LH_AGREES_REFL]; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC LH_LOADED_COMPLETE THEN MAP_EVERY EXISTS_TAC [`e:lh_item list`;`cap:num`] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN MATCH_MP_TAC LH_DESCRIPTOR_CLASS THEN
  ASM_MESON_TAC[LH_LIVE; LH_WIDE_ORDER]);;
