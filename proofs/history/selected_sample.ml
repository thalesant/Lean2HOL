let LH_SELECTED_SAMPLE = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d z N J G label.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) (lh_pars (HD fs)) xs d /\ z IN lh_row_range vs
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        let exp = APPEND e (lh_permit r (lh_headers m wide)) in
        let pick = lh_pick_row e exp m r cap wide ps h vs in
        let slots = FST (lh_at_row vs pick z) and ev = lh_eval k w r in
        let fields = lh_fields (EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide))) in
        !shape ys endd n u i ds ts sample.
          lh_selected_scope k v exp m r cap wide ps N J G label i /\
          lh_walk_fields k v r d fields ys endd /\ lh_match_given k slots shape ys /\
          lh_branch_at k d slots shape n u i ds ts /\
          shape IN lh_choices k ev d slots /\ sample IN lh_samples k ev u ds
          ==> n < LENGTH fields /\ ?f inputs codes.
                EL n fields = lh_assume f /\ sample = lh_tuple k inputs /\
                ALL (lh_valid k) inputs /\
                lh_follow k (lh_notes k v r N J G (lh_before_field d ys n) (\j. {}) f)
                  inputs codes (label i) (MAP (ev (lh_extend_tuple k u sample)) ts)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LH_SELECTED_BRANCH) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN(LABEL_TAC "branch") THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "branch" (MP_TAC o SPECL [`shape:A`;`ys:A list`;`endd:num->A`;`n:num`;
    `u:num->A`;`i:num`;`ds:lh_term list`;`ts:lh_term list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_OBSERVATION_STABILITY) THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  SUBGOAL_THEN `lh_fits (k:num->A->bool) w r (lh_pars (HD fs)) d` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`lh_pars (HD fs)`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
      `[]:lh_entry list`;`\j:num. lh_star (k:num->A->bool)`;`xs:A list`;`d:num->A`] LH_WALK_FITS) THEN
    ASM_REWRITE_TAC[APPEND; LH_FITS_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_bounded (k:num->A->bool) (lh_eval k w r)
    (lh_layout_height r cap (lh_height (HD fs))) u ds` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_BRANCH_BOUND THEN
    MAP_EVERY EXISTS_TAC [`FST (lh_at_row vs (lh_pick_row e (APPEND e (lh_permit r (lh_headers m wide)))
      m r cap wide (lh_pars (HD fs)) (lh_height (HD fs)) vs) z)`;`d:num->A`;`shape:A`;
      `n:num`;`i:num`;`ts:lh_term list`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[LH_LAYOUT_HEIGHT] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC (REWRITE_RULE[o_THM] LH_COMPILED_LAYOUT) THEN ASM_MESON_TAC[LH_WIDE_ORDER; LH_LIVE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ds:lh_term list`;`k:num->A->bool`;`lh_eval (k:num->A->bool) w r`;
    `u:num->A`;`lh_layout_height r cap (lh_height (HD fs))`;`ts:lh_term list`;
    `(label:num->num) i`;`sample:A`] LH_SAMPLE_ROUTE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`f:lh_term`;`xs':A list`;`cs:A list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
