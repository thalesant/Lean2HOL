let LH_SELECTED_BRANCH = prove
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
        !shape ys endd n u i ds ts.
          lh_selected_scope k v exp m r cap wide ps N J G label i /\
          lh_walk_fields k v r d fields ys endd /\ lh_match_given k slots shape ys /\
          lh_branch_at k d slots shape n u i ds ts
          ==> n < LENGTH fields /\ ?f l. EL n fields = lh_assume f /\
               lh_exposure k v r N J G (lh_before_field d ys n) (\j. {}) f
                 (lh_input_route k ev u ds ts (label i)) l`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] LH_COMPARISON_INPUTS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  MP_TAC(SPECL [`e:lh_item list`;`APPEND e (lh_permit r (lh_headers m wide))`;`m:num`;
    `r:num->num`;`cap:num`;`wide:lh_family list`;`lh_pars (HD fs)`;`lh_height (HD fs)`;
    `vs:lh_view list`;`z:num`] LH_CHOSEN_TRACE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_WIDE_ORDER]; ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_SELECTED_ROW THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`APPEND e (lh_permit r (lh_headers m wide))`;
    `m:num`;`cap:num`;`wide:lh_family list`;`lh_pars (HD fs)`;`lh_height (HD fs)`;
    `lh_row_index vs z`;`lh_results (lh_row_ctor vs z)`;`lh_row_shapes vs z`;
    `FST (lh_at_row vs (lh_pick_row e (APPEND e (lh_permit r (lh_headers m wide)))
      m r cap wide (lh_pars (HD fs)) (lh_height (HD fs)) vs) z)`;
    `SND (lh_at_row vs (lh_pick_row e (APPEND e (lh_permit r (lh_headers m wide)))
      m r cap wide (lh_pars (HD fs)) (lh_height (HD fs)) vs) z)`;
    `shape:A`;`endd:num->A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_DERIVATION_SUPPORT THEN ASM_MESON_TAC[LH_LIVE; LH_PREPARED;
       LH_REGISTER_LAWS; LH_REGISTER]; ASM_MESON_TAC[LH_CHECK_FAMILIES]]);;

let LH_INSTALLED_BRANCH = prove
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
        lh_marked_scope k v exp m r cap wide ps N J G label
        ==> !shape ys endd n u i ds ts.
          lh_walk_fields k v r d fields ys endd /\ lh_match_given k slots shape ys /\
          lh_branch_at k d slots shape n u i ds ts
          ==> n < LENGTH fields /\ ?f l. EL n fields = lh_assume f /\
               lh_exposure k v r N J G (lh_before_field d ys n) (\j. {}) f
                 (lh_input_route k ev u ds ts (label i)) l`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL LH_SELECTED_BRANCH) THEN ASM_SIMP_TAC[LET_DEF; LET_END_DEF; LH_ALL_SELECTED]);;
