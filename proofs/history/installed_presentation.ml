let LH_INSTALLED_PRESENTATION = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let sys = lh_truth_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result in
    let D = lh_index_domain k w r d wide and copy = \i. ~(i < LENGTH fs) in
    let pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | D z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_leval r h = 0
    ==> (!j. j IN lh_row_range vs ==> lh_layout k ev (SUC cap) d (rows j)) /\
        lh_predicate_presentation k ev d (lh_row_range vs) rows (lh_row_index vs)
            result (lh_mix copy X P) (lh_written_at k u r d wide vs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL params LH_COMPARISON_INPUTS) THEN
  MP_TAC(ISPECL params LH_PUBLIC_AT) THEN
  MP_TAC(ISPECL params LH_COMPARISON_ROOT) THEN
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
  ABBREV_TAC `exp = APPEND e (lh_permit r (lh_headers m wide))` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`] LH_COMPILED_INDICES) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  ABBREV_TAC `pick = lh_pick_row e exp m r cap wide ps h vs` THEN
  SUBGOAL_THEN `lh_pred_header (k:num->A->bool) (lh_eval k w r) d (lh_row_range vs)
     (FST o lh_at_row vs pick) (lh_row_index vs) (SND o lh_at_row vs pick) = c`
    ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[LH_DESCRIPTOR_CODE; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. lh_star (k:num->A->bool) IN lh_el k (c z) ==>
                  lh_index_domain k w r d wide z` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`lh_eval (k:num->A->bool) w r`;`d:num->A`;
      `lh_row_range vs`;`FST o lh_at_row vs pick`;`lh_row_index vs`;
      `SND o lh_at_row vs pick`;`lh_index_domain (k:num->A->bool) w r d wide`] LH_TRUTH_DOMAIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`u:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`d:num->A`;`xs:A list`;`c:num#A list->A`;
    `lh_public_code (k:num->A->bool) u r d vs`;`\i. ~(i < LENGTH (fs:lh_family list))`]
    LH_LOADED_TRUTHS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
      `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`;`j:num`] LH_COMPILED_LAYOUT) THEN
    ASM_REWRITE_TAC[LH_LAYOUT_HEIGHT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`u:lh_symbol->A list->A`;
    `e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`;`code:num#A list->A`;
    `lh_mix (\i. ~(i < LENGTH (fs:lh_family list)))
      (lh_generated (lh_truth_rules (k:num->A->bool) (lh_eval k w r) d (lh_row_range vs)
        (FST o lh_at_row vs pick) (lh_row_index vs) (SND o lh_at_row vs pick))
       DIFF lh_copy_mask (\i. ~(i < LENGTH fs)))
      (lh_copy_truths k (\i. ~(i < LENGTH fs)) code)`] LH_PRESENT_WRITTEN) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;
    `lh_truth_rules (k:num->A->bool) (lh_eval k w r) d (lh_row_range vs)
      (FST o lh_at_row vs pick) (lh_row_index vs) (SND o lh_at_row vs pick)`;
    `\i. ~(i < LENGTH (fs:lh_family list))`;`code:num#A list->A`] LH_MIX_CODES) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REWRITE_TAC[LH_TRUTH_GENERATED; GSYM LH_PRED_HEADER; FORALL_PAIR_THM; FST] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; SIMP_TAC[]]);;
