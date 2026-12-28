let LH_COMPARISON_ROW = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d z.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) (lh_pars (HD fs)) xs d /\ z IN lh_row_range vs
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let orig = lh_root_table k w e m r cap fs wide ps h vs in
        let v = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        let c = lh_descriptor_code k w orig e m r cap wide ps h vs d in
        let code = lh_loaded_code k v r m wide xs d c in
        let exp = APPEND e (lh_permit r (lh_headers m wide)) in
        let pick = lh_pick_row e exp m r cap wide ps h vs in
        let slots = FST (lh_at_row vs pick z) and ev = lh_eval k w r in
        let fields = lh_fields (EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide))) in
        (!x. x IN lh_choices k ev d slots ==>
          let b = code o lh_port_target k ev d slots 0 x in
          lh_wired k ev d slots 0 x b /\
          (!ys. lh_actual_fields k ev d slots 0 x b ys <=>
             lh_match_given k slots x ys /\ ?u. lh_walk_fields k v r d fields ys u)) /\
        (!ys u. lh_walk_fields k v r d fields ys u ==>
           lh_index_at (lh_eval k v r) u (lh_row_index vs z) (lh_results (lh_row_ctor vs z)) =
           lh_index_at ev (lh_extend_tuple k d (lh_field_tuple k slots ys))
             (lh_row_index vs z) (SND (lh_at_row vs pick z)))`,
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
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_DIRECT_ROW) THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`APPEND e (lh_permit r (lh_headers m wide))`;
    `m:num`;`cap:num`;`wide:lh_family list`;`lh_pars (HD fs)`;`lh_height (HD fs)`;
    `lh_row_shapes vs z`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[LH_LIVE]);;
