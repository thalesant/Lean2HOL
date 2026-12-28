let LH_HEADER_RUN = prove
 (`!k:num->A->bool v e m r cap fs ps h i xs d ys.
    oc_sizes k /\ lh_realization k v e m r cap /\
    lh_live k (APPEND e (lh_permit r (lh_headers m fs))) v /\
    lh_check_families e m r cap fs ps h /\
    lh_walk_fields k v r (\j. lh_star k) ps xs d /\ lh_index_domain k v r d fs (i,ys)
    ==> lh_run_args k (v (lh_global (lh_name (EL i fs)) (list_of_seq r m)) []) (APPEND xs ys)
        IN lh_class k (lh_leval r h)`,
  REWRITE_TAC[LH_INDEX_DOMAIN; FST; SND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`i:num`] LH_HEADER_FACTS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `u:num->A` o MATCH_MP LH_WALK_INDEX) THEN
  MP_TAC(ISPECL [`APPEND (lh_pars (EL i fs)) (lh_indices (EL i fs))`;`k:num->A->bool`;
    `v:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`[]:lh_entry list`;
    `lh_sort_tm (lh_height (EL i fs))`;`SUC (lh_leval r h)`] LH_APPLY_TELESCOPE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LH_EVAL; LH_SORT_CLASS] THEN ASM_MESON_TAC[LH_BINDERS; ALL_APPEND]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`\j:num. lh_star (k:num->A->bool)`;`APPEND (xs:A list) ys`;
    `u:num->A`;`(v:lh_symbol->A list->A) (lh_global (lh_name (EL i fs)) (list_of_seq r m)) []`]) THEN
  ASM_SIMP_TAC[LH_EVAL; LH_EL_POINTS; LH_FITS_EMPTY] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LH_WALK_JOIN THEN EXISTS_TAC `d:num->A` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LH_ALIGN_WALK; LH_FITS_EMPTY];
    REWRITE_TAC[LH_CLOSE; ITLIST_APPEND] THEN
    ASM_MESON_TAC[REWRITE_RULE[LH_HEADER; LH_CLOSE] LH_HEADER_MEMBER]]);;

(* Values outside the index domain are used only to totalize the map. *)
let LH_LOADED_CODE = new_definition
 `lh_loaded_code (k:num->A->bool) v r m fs xs d fallback (q:num#A list) =
    if lh_index_domain k v r d fs q then
      lh_run_args k (v (lh_global (lh_name (EL (FST q) fs)) (list_of_seq r m)) [])
                    (APPEND xs (SND q))
    else fallback q`;;

let LH_LOADED_COMPLETE = prove
 (`!k:num->A->bool v e m r cap fs ps h xs d fallback.
    oc_sizes k /\ lh_realization k v e m r cap /\
    lh_live k (APPEND e (lh_permit r (lh_headers m fs))) v /\
    lh_check_families e m r cap fs ps h /\
    lh_walk_fields k v r (\j. lh_star k) ps xs d /\
    (!q. fallback q IN lh_class k (lh_leval r h))
    ==> lh_completes k v r m fs ps d (lh_loaded_code k v r m fs xs d fallback) /\
        (!q. lh_loaded_code k v r m fs xs d fallback q IN lh_class k (lh_leval r h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_COMPLETES; LH_VARS; GSYM MAP_REVERSE; MAP_LIST_OF_SEQ; o_DEF;
      ADD_CLAUSES; LH_EVAL; ETA_AX] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_WALK_SEQUENCE) THEN
    ASM_SIMP_TAC[LH_LOADED_CODE; FST; SND];
    REWRITE_TAC[FORALL_PAIR_THM; LH_LOADED_CODE; FST; SND] THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[LH_HEADER_RUN]]);;
