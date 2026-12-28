let LH_RETAIN_PUBLIC = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d t.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs and pub = lh_public_code k u r d vs in
    let args = \i. MAP (lh_eval k v r d) (lh_fixed_args (EL i vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ 0 < l /\
    (!z. D z /\ LENGTH fs <= FST z ==>
         lh_track k l (b (FST z)) (lh_original_desc k l b args z) (\n. t n z) (pub z) /\
         lh_written_steps k u r d wide l b t z /\
         lh_written_cases k u r d wide vs b pub t z)
    ==> ?a. !z. D z ==>
         lh_track k l (b (FST z)) (lh_original_desc k l b args z) (\n. a n z) (pub z) /\
         lh_written_steps k u r d wide l b a z /\
         lh_written_cases k u r d wide vs b pub a z`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL params LH_COMPARISON_INPUTS) THEN
  MP_TAC(ISPECL params LH_PUBLIC_AT) THEN
  MP_TAC(ISPECL (params @ [`t:num->num#A list->A`]) LH_RESTORE_PUBLIC) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  ABBREV_TAC `c = lh_descriptor_code (k:num->A->bool) w v e m r cap wide ps h vs d` THEN
  ABBREV_TAC `code = lh_loaded_code (k:num->A->bool) u r m wide xs d c` THEN
  SUBGOAL_THEN `lh_prepared e /\ lh_realization (k:num->A->bool) w e m r cap /\
    lh_fits k w r ps d /\ MAP lh_outline wide = MAP (lh_outline o lh_spec) vs`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE; LH_WIDE_ORDER; LH_PARAMS_AGREE; LH_AGREES_REFL; LH_BLOCK_CONTEXT];
    ALL_TAC] THEN
  SUBGOAL_THEN `lh_completes (k:num->A->bool) u r m wide ps d c` ASSUME_TAC THENL
   [REWRITE_TAC[LH_COMPLETES] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `lh_index_domain (k:num->A->bool) w r d wide (i,ys)` ASSUME_TAC THENL
     [MATCH_MP_TAC LH_INDEX_RETURN THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(code:num#A list->A) (i,ys)` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LH_COMPLETES]; ASM_MESON_TAC[]]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`u:lh_symbol->A list->A`;
    `e:lh_item list`;`APPEND e (lh_permit r (lh_headers m wide))`;`m:num`;`r:num->num`;
    `cap:num`;`wide:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;
    `d:num->A`;`\i. MAP (lh_eval (k:num->A->bool) v r d) (lh_fixed_args (EL i vs))`]
    LH_RETAIN_POSITIVE) THEN
  SUBGOAL_THEN `~(lh_leval r h = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> let eq = GEN_REWRITE_RULE RAND_CONV [LH_DESCRIPTOR_CODE] (SYM th) in
    MP_TAC eq THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN(ASSUME_TAC o SYM)) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  EXISTS_TAC `lh_level_view (k:num->A->bool) (lh_leval r h) (lh_eval k w r) d
    (lh_original_label k (lh_leval r h) r vs)
    (lh_ordered_table wide (\i j. FST (lh_pick_row e (APPEND e (lh_permit r (lh_headers m wide)))
                                       m r cap wide ps h vs i j)))` THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:num#A list`) THEN
  ASM_SIMP_TAC[LH_WRITTEN_CASES]);;
