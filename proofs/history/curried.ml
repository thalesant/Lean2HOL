let LH_WALK_INDEX = prove
 (`!es k:num->A->bool w r d ys. lh_index_spine k (lh_eval k w r) d es ys ==>
    ?u. lh_walk_fields k w r d es ys u`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_INDEX_SPINE; LH_WALK_FIELDS] THEN ASM_MESON_TAC[]);;

let LH_CURRIED_HEADER = prove
 (`!k:num->A->bool w e m r cap fs ps h i f.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_check_families e m r cap fs ps h /\
    i < LENGTH fs /\
    (!d q. lh_fits k w r ps d /\ lh_index_domain k w r d fs q ==>
           f d q IN lh_class k (lh_leval r h))
    ==> lh_header_value k w r fs i f IN
            lh_el k (lh_eval k w r (\j. lh_star k) (lh_header (EL i fs))) /\
        (!xs d ys. lh_walk_fields k w r (\j. lh_star k) ps xs d /\
           lh_index_domain k w r d fs (i,ys) ==>
           lh_run_args k (lh_header_value k w r fs i f) (APPEND xs ys) = f d (i,ys))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`i:num`] LH_HEADER_FACTS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  let args = [`APPEND (lh_pars (EL i fs)) (lh_indices (EL i fs))`;`k:num->A->bool`;
    `w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`[]:lh_entry list`;
    `lh_completion fs i (f:(num->A)->num#A list->A)`;`lh_sort_tm (lh_height (EL i fs))`;
    `SUC (lh_leval r h)`] in
  MP_TAC(ISPECL args LH_TYPED_ABSTRACT) THEN MP_TAC(ISPECL args LH_RUN_TELESCOPE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LH_EVAL; LH_EL_POINTS; LH_SORT_CLASS; APPEND] THEN
    ASM_MESON_TAC[LH_HEADER_END; LH_BINDERS; ALL_APPEND]; DISCH_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LH_EVAL; LH_EL_POINTS; LH_SORT_CLASS; APPEND] THEN
    ASM_MESON_TAC[LH_HEADER_END; LH_BINDERS; ALL_APPEND]; STRIP_TAC] THEN
  REWRITE_TAC[LH_HEADER_VALUE] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `\j:num. lh_star (k:num->A->bool)`) THEN
    REWRITE_TAC[LH_FITS_EMPTY; LH_CLOSE; LH_HEADER; ITLIST_APPEND] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_INDEX_DOMAIN; FST; SND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `u:num->A` o MATCH_MP LH_WALK_INDEX) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`fs:lh_family list`;
    `i:num`;`d:num->A`;`ys:A list`;`u:num->A`;`f:(num->A)->num#A list->A`] LH_COMPLETION_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LH_FITS_EMPTY] THEN
  MATCH_MP_TAC LH_WALK_JOIN THEN EXISTS_TAC `d:num->A` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[LH_ALIGN_WALK; LH_FITS_EMPTY]);;
