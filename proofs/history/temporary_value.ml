let LH_REALIZE_HEADERS = prove
 (`!k:num->A->bool w e m r cap fs ps h f.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_check_families e m r cap fs ps h /\
    (!d q. lh_fits k w r ps d /\ lh_index_domain k w r d fs q ==>
           f d q IN lh_class k (lh_leval r h))
    ==> let v = lh_set_headers k w r m fs f in
      lh_agrees (lh_vocab e) w v /\ lh_live k (APPEND e (lh_permit r (lh_headers m fs))) v /\
      (!i xs d ys. i < LENGTH fs /\ lh_walk_fields k w r (\j. lh_star k) ps xs d /\
        lh_index_domain k w r d fs (i,ys) ==>
        lh_run_args k (v (lh_global (lh_name (EL i fs)) (list_of_seq r m)) [])
                      (APPEND xs ys) = f d (i,ys))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_prepared e /\ lh_fresh e (lh_names fs) /\
      lh_realization (k:num->A->bool) w e m r cap` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE; LH_CHECK_FAMILIES]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_agrees (lh_vocab e) w (lh_set_headers (k:num->A->bool) w r m fs f)`
  ASSUME_TAC THENL [ASM_MESON_TAC[LH_SET_OLD]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `!i. i < LENGTH fs ==>
    lh_header_value (k:num->A->bool) w r fs i f IN
           lh_el k (lh_eval k w r (\j. lh_star k) (lh_header (EL i fs))) /\
        (!xs d ys. lh_walk_fields k w r (\j. lh_star k) ps xs d /\
           lh_index_domain k w r d fs (i,ys) ==>
           lh_run_args k (lh_header_value k w r fs i f) (APPEND xs ys) = f d (i,ys))`
  ASSUME_TAC THENL [ASM_MESON_TAC[LH_CURRIED_HEADER]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[LH_SET_AT]] THEN
  MATCH_MP_TAC LH_SIGS_LIVE THEN EXISTS_TAC `w:lh_symbol->A list->A` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LH_ONLY_SIGS; LH_HEADERS; MEM_MAP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MEM_EXISTS_EL]) THEN
    ASM_MESON_TAC[LH_FRESH_HEADER_AT];
    REWRITE_TAC[LH_HEADERS; MEM_MAP; injectivity "lh_item"] THEN MESON_TAC[];
    ASM_MESON_TAC[LH_HEADER_SCOPE];
    REWRITE_TAC[LH_HEADERS; MEM_MAP; injectivity "lh_item"] THEN REWRITE_TAC[MEM_EXISTS_EL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LH_SIGS_KEY THEN MAP_EVERY EXISTS_TAC
      [`w:lh_symbol->A list->A`;`e:lh_item list`;`cap:num`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[LH_CHECK_FAMILIES; GSYM ALL_MEM; LH_HEADER_OK; LET_DEF; LET_END_DEF]) THEN
      ASM_MESON_TAC[MEM_EL];
      ASM_MESON_TAC[LH_SET_AT]]]);;
