let LH_RESTORED_CONNECTED = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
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
    (!z. D z ==> c z = public z)
    ==> lh_loaded_code k u r m wide xs d c = c /\
        lh_completes k u r m wide ps d c /\
        lh_connected k ev d (lh_row_range vs) rows (lh_row_index vs) result node c /\
        (!z. c z IN lh_class k (lh_leval r h) /\ lh_el k (c z) = lh_fiber sys z) /\
        (0 < lh_leval r h ==> lh_distinguishes k ev d rows sys) /\
        (!s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
          let z = lh_shape_index k ev d (lh_row_index vs) result s in
          D z /\ c z = public z /\ lh_el k (public z) = lh_fiber sys z /\
          (!f. lh_make k (lh_leval r h) (public z) (lh_row_tag vs (lh_row_number k s))
               (lh_stored k ev d rows s f F) = node s f) /\
          (!x. x IN lh_shape_ports k ev d rows s ==>
             let p = lh_shape_target k ev d rows s x in
             D p /\ c p = public p /\ lh_el k (public p) = lh_fiber sys p))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL params LH_COMPARISON_INPUTS) THEN
  MP_TAC(ISPECL params LH_PUBLIC_AT) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  ABBREV_TAC `c = lh_descriptor_code (k:num->A->bool) w v e m r cap wide ps h vs d` THEN
  ABBREV_TAC `code = lh_loaded_code (k:num->A->bool) u r m wide xs d c` THEN
  SUBGOAL_THEN `lh_prepared e /\ lh_realization (k:num->A->bool) w e m r cap /\
    lh_fits k w r ps d /\ MAP lh_outline wide = MAP (lh_outline o lh_spec) vs`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE; LH_WIDE_ORDER; LH_PARAMS_AGREE; LH_AGREES_REFL; LH_BLOCK_CONTEXT]; ALL_TAC] THEN
  SUBGOAL_THEN `(code:num#A list->A) = c` SUBST_ALL_TAC THENL
   [EXPAND_TAC "code" THEN MATCH_MP_TAC LH_RESTORED_LOADED THEN
    MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`e:lh_item list`;`cap:num`;
      `ps:lh_entry list`;`h:lh_level`;`lh_public_code (k:num->A->bool) u r d vs`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`] LH_DESCRIPTOR_CONNECTED) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CONNECTED_BOUNDARY) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_COMPILED_INDICES) THEN
  ASM_REWRITE_TAC[]);;

let LH_RESTORED_REPACK = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z)
    ==> !j. j IN lh_row_range vs ==>
        let slots = rows j and ts = result j in
        (!q ys. lh_written_at k u r d wide vs q j ys ==>
           lh_field_tuple k slots ys IN lh_choices k ev d slots /\
           lh_match_given k slots (lh_field_tuple k slots ys) ys /\
           q = lh_index_at ev (lh_extend_tuple k d (lh_field_tuple k slots ys)) (lh_row_index vs j) ts) /\
        (!x ys. x IN lh_choices k ev d slots ==>
          (lh_actual_fields k ev d slots 0 x (c o lh_port_target k ev d slots 0 x) ys <=>
           lh_match_given k slots x ys /\
           lh_written_at k u r d wide vs
              (lh_index_at ev (lh_extend_tuple k d x) (lh_row_index vs j) ts) j ys))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL params LH_COMPARISON_INPUTS) THEN
  MP_TAC(ISPECL params LH_RESTORED_CONNECTED) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_REPACK_ALL) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_LIVE; LH_WIDE_ORDER]);;
