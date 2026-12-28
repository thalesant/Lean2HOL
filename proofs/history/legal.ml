let LH_COMPILED_INDICES = prove
 (`!k:num->A->bool w e exp m r cap wide ps h vs d.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_check_families e m r cap wide ps h /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs
    ==> let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
        let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
        let legal = lh_index_domain k w r d wide in
        !s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
            legal (lh_shape_index k ev d (lh_row_index vs) result s) /\
            !x. x IN lh_shape_ports k ev d rows s ==> legal (lh_shape_target k ev d rows s x)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_eval (k:num->A->bool) w r`;`lh_layout_height r cap h`;
    `d:num->A`;`lh_row_range vs`;
    `FST o lh_at_row vs (lh_pick_row e exp m r cap wide ps h vs)`;`s:A`] LH_SHAPE_LAYOUT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[LH_LAYOUT_HEIGHT] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[LH_COMPILED_LAYOUT]]; ALL_TAC] THEN
  REWRITE_TAC[LH_SHAPE_INDEX; LH_SHAPE_TARGET; LH_SHAPE_PORTS; LET_DEF; LET_END_DEF; o_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
    `wide:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;
    `lh_row_number (k:num->A->bool) s`] LH_CHOSEN_TRACE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_FIELD_LEGAL THEN ASM_MESON_TAC[LH_TRACK_START]);;

let LH_INSTALL_TARGETS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out d.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r (lh_pars (HD fs)) d /\
    lh_install e m r cap fs ks hits wide vs packs out
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let exp = APPEND e (lh_permit r (lh_headers m wide)) in
        let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
        let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
        lh_targets k ev d (lh_row_range vs) rows (lh_row_index vs) result
                   (lh_index_domain k w r d wide)`,
  REWRITE_TAC[LH_INSTALL; LH_TARGETS; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `APPEND e (lh_permit r (lh_headers m wide))`;`m:num`;`r:num->num`;`cap:num`;
    `wide:lh_family list`;`lh_pars (HD fs)`;`lh_height (HD fs)`;`vs:lh_view list`;
    `d:num->A`] LH_COMPILED_INDICES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_WIDE_ORDER];
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[]]);;
