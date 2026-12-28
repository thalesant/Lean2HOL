let LH_WATCH_SORT = prove
 (`!k:num->A->bool w e m r cap ctx N J G d h x y u.
    lh_watch k w e m r cap ctx N J G d h /\ lh_derives e m r cap (lh_eq ctx x y (lh_sort_tm u))
    ==> ~N (lh_eval k w r d y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`lh_derives e m r cap`,`p:lh_goal->bool`;`ctx:lh_entry list`,`g:lh_entry list`;
     `lh_sort_tm u`,`t:lh_term`] (SPEC_ALL LH_WATCH_VALUE)) THEN
  ASM_REWRITE_TAC[LH_EVAL] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_WATCH]) THEN
  MATCH_MP_TAC (ISPEC `k:num->A->bool` LH_CLASS_UNMASKED) THEN EXISTS_TAC `lh_leval r u` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_EL_POINTS]);;

let LH_WATCH_CLEAR = prove
 (`!k:num->A->bool w e m r cap ctx N J G d h f us xs u.
    lh_watch k w e m r cap ctx N J G d h /\
    lh_prefix e m r cap (lh_derives e m r cap) ctx f us xs (lh_sort_tm u)
    ==> lh_clear N (lh_eval k w r d) (lh_const_tm f us) xs`,
  REWRITE_TAC[LH_PREFIX] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[LH_HAS] o MATCH_MP LH_SPINE_END) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_WATCH]) THEN
  MP_TAC(ISPECL [`xs:lh_term list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`ctx:lh_entry list`;`N:A->bool`;`d:num->A`;
    `lh_derives e m r cap`;`lh_const_tm f us`;`a:lh_term`;`lh_sort_tm u`] LH_CLEAR_SPINE_IFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN ASM_MESON_TAC[LH_WATCH_SORT]);;

let LH_WATCH_SELECTED = prove
 (`!k:num->A->bool w e m r cap wide ps N J P label i.
    let key = lh_global (lh_name (EL i wide)) (list_of_seq r m) in
    let note = lh_header_mark k N (label i) (w key []) (LENGTH (lh_indices (EL i wide))) (LENGTH ps) in
    let H = lh_overlay P wide key note in
    (!ctx d. lh_binders ctx /\ lh_fits k w r ctx d ==>
        lh_watch k w e m r cap ctx N J H d (\j. {}))
    ==> lh_selected_scope k w e m r cap wide ps N J H label i`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_SELECTED_SCOPE] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_OVERLAY]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> FIRST_ASSUM(ASSUME_TAC o C MATCH_MP th o
    SPECL [`g:lh_entry list`;`d:num->A`])) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[LH_WATCH_SORT; LH_PATH_EQ]; ASM_MESON_TAC[LH_WATCH_CLEAR]]);;

let LH_SCOPE_WATCH = prove
 (`!k:num->A->bool w old e m r cap ctx N J G d h.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders ctx /\ lh_fits k w r ctx d /\
    lh_primitives_ready k w e m r cap /\ (lh_present e lh_nat_roles ==> lh_num_mask k w e N) /\
    lh_quot_observers k w e m r cap ctx N G d /\
    (lh_present e lh_text_roles ==> lh_string_notes k w e r N J G d h) /\
    (!i. lh_admissible N (d i) (h i)) /\
    (!z. N z ==> ~(z = lh_star k) /\ lh_label k z = 7) /\
    (!c n us b a. lh_decl e m r cap c us a /\ MEM (lh_delta c n b) e
        ==> G (lh_global c (MAP (lh_leval r) us)) =
            lh_notes k w r N J G d h (lh_inst (lh_actuals us) b)) /\
    lh_peer_installed k w e m r cap ctx N J G d h /\
    lh_projection_calls k w old e m r cap N J G
    ==> lh_watch k w e m r cap ctx N J G d h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_PRIMITIVE_WATCH THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[LH_NO_LOCAL_DEFINITION];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL LH_OBS_PROJECTION_TABLE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]]);;
