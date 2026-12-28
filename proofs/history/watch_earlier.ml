let LH_WATCH_EARLIER = prove
 (`!k:num->A->bool w old m r cap wide ps base g N J P note.
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let G = lh_overlay P wide (lh_global g []) note in
    oc_sizes k /\ lh_live k e w /\ ~lh_named e g /\ (!z. lh_pure (P z)) /\
    lh_prepared old /\ lh_indexed old /\ lh_projection_calls k w old e m r cap N J G /\
    (!ctx d. lh_fits k w r ctx d ==> lh_quot_observers k w e m r cap ctx N G d) /\
    (!ctx d h. lh_paint_frame k w r N ps base ctx d h ==> lh_watch k w e m r cap ctx N J G d h) /\
    (!Q ctx d h p x y t. lh_inert_cuts old Q /\
        (!z. Q z ==> lh_eval k w r base z = w (lh_global g []) []) /\
        lh_paint_frame k w r N ps base ctx d h /\
        (!z. p z ==> lh_derives e m r cap z) /\ p (lh_eq ctx x y t) /\ lh_iota e m r cap p ctx x y t
        ==> lh_marked_step k w r N J G d h Q g (LENGTH ctx - LENGTH ps) x y)
    ==> lh_earlier_observer k w old m r cap N J G wide ps base g`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_EARLIER_OBSERVER] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`P:lh_symbol->A lh_note->bool`;`wide:lh_family list`;`g:num`;
    `[]:num list`;`note:A lh_note->bool`] (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OVERLAY_PURE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MP_TAC(ISPECL [`P:lh_symbol->A lh_note->bool`;`old:lh_item list`;`m:num`;`r:num->num`;
     `wide:lh_family list`;`g:num`;`note:A lh_note->bool`] LH_OVERLAY_EARLIER) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MEM_MAP] THEN MESON_TAC[MEM_EL];
    ASM_MESON_TAC[];
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_SCOPE_DISPATCH THEN EXISTS_TAC `old:lh_item list` THEN
    ASM_SIMP_TAC[LH_TEMPORARY_NAMES] THEN ASM_MESON_TAC[]]);;
