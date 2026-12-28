let LH_CONSTRUCTOR_OUTPUT = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y l limit.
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
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    lh_root_operations k w v y m r fs ps h /\
    (!z. D z ==> c z = public z)
    ==> !s f. lh_applicable sys (s,f) ==>
          let z = lh_shape_index k ev d (lh_row_index vs) result s in
          let j = lh_row_number k s and ys = lh_stored k ev d rows s f F in
          let view = EL (lh_row_index vs j) vs in
          let a = lh_run_args k (lh_eval k y r d
            (lh_call (lh_cname (lh_row_ctor vs j)) (lh_levels view) (lh_fixed_args view))) ys in
          a = lh_make k (lh_leval r h) (public z) (lh_row_tag vs j) ys /\
          D z /\ j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys /\
          lh_out sys (s,f) = (z,a) /\ a IN lh_el k (public z)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL (args @ [`y:lh_symbol->A list->A`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`]) LH_WRITTEN_CALL) THEN
  MP_TAC(ISPECL args LH_RESTORED_OUTPUT) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "out")] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "out" (MP_TAC o SPECL [`s:A`;`f:A->A`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC (TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let LH_SELECTED_OUTPUT = prove
 (`!k:num->A->bool raw next w e a m fs ks hits wide vs packs q roots bundles xs d s l limit.
    let r = lh_select_levels e a (list_of_seq s m) and cap = lh_select_cap e a in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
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
    lh_backs e a s /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    (!g. MEM g fs ==> lh_owner_laws k w v m r ps h g) /\
    (!z. D z ==> c z = public z)
    ==> !shape f. lh_applicable sys (shape,f) ==>
          let z = lh_shape_index k ev d (lh_row_index vs) result shape in
          let j = lh_row_number k shape and ys = lh_stored k ev d rows shape f F in
          let view = EL (lh_row_index vs j) vs in
          let a = lh_run_args k (lh_eval k y r d
            (lh_call (lh_cname (lh_row_ctor vs j)) (lh_levels view) (lh_fixed_args view))) ys in
          a = lh_make k (lh_leval r h) (public z) (lh_row_tag vs j) ys /\
          D z /\ j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys /\
          lh_out sys (shape,f) = (z,a) /\ a IN lh_el k (public z)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let a = `a:lh_tx#lh_item list#(lh_item list)list` and w = `w:lh_symbol->A list->A` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  MP_TAC(ISPECL ([`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    `e:lh_item list`;w;a] @ tx @ [`s:num->num`]) LH_BASE_TABLE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL ([`k:num->A->bool`;w;`e:lh_item list`;`m:num`;`lh_select_levels e a (list_of_seq s m)`;
    `lh_select_cap e a`] @ tl tx @ [`APPEND e (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`;`lh_advance (k:num->A->bool) raw (lh_with_roots k (lh_with_ctors k next)) e w a`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`]) LH_CONSTRUCTOR_OUTPUT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[LH_ROOT_OPERATIONS; LET_DEF; LET_END_DEF] THEN ASM_MESON_TAC[]);;
