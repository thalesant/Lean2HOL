let LH_ARG_COUNT = prove
 (`!es p q g c u xs ys js ts.
    lh_arg_trace p q g c u xs ys es js ts ==> LENGTH js = LENGTH es`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ARG_TRACE] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN ASM_MESON_TAC[]);;

let LH_SELECTED_END = prove
 (`!k:num->A->bool w e m r cap fs ps N J G label q g c u i js a ts d x l.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_selected_scope k w e m r cap fs ps N J G label i /\ lh_binders g /\ lh_fits k w r g d /\
    lh_path (lh_derives e m r cap) g x a (lh_sort_tm l) /\
    lh_endpoint_trace e m r cap (lh_derives e m r cap) q fs ps g c u i js a ts
    ==> lh_exposure k w r N J G d (\j. {}) x
          (lh_input_route k (lh_eval k w r) (d o u) [] ts (label i)) 0`,
  REWRITE_TAC[LH_SELECTED_SCOPE; LH_ENDPOINT_TRACE; LH_ENDPOINT; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`g:lh_entry list`;`d:num->A`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `xs = lh_vars (LENGTH (ps:lh_entry list)) (LENGTH (g:lh_entry list) - LENGTH ps)` THEN
  ABBREV_TAC `f = lh_const_tm (lh_name (EL i fs)) (lh_formals m)` THEN
  SUBGOAL_THEN `lh_clear N (lh_eval (k:num->A->bool) w r d) f (APPEND xs js)` MP_TAC THENL
   [EXPAND_TAC "f" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LH_CLEAR_APPEND) THEN
  REWRITE_TAC[LH_EXPOSURE] THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`lh_apps f xs`;`js:lh_term list`;`(label:num->num) i`] THEN
  ASM_REWRITE_TAC[LH_INPUT_ROUTE; LH_ADMISSIBLE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_TRAIL_PATH THEN MAP_EVERY EXISTS_TAC
      [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;`lh_sort_tm l`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_CALL; LH_APPS_APPEND]) THEN ASM_MESON_TAC[];
    MATCH_MP_TAC LH_PARAMETER_MARKS THEN ASM_REWRITE_TAC[LH_ADMISSIBLE] THEN
    SUBGOAL_THEN `LENGTH (js:lh_term list) = LENGTH (lh_indices (EL i fs))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_ARG_COUNT]; ALL_TAC] THEN
    EXPAND_TAC "f" THEN EXPAND_TAC "xs" THEN
    REWRITE_TAC[LH_NOTES; LH_EVAL; LH_FORMAL_KEY; LH_VARS; LENGTH_REVERSE; LENGTH_LIST_OF_SEQ] THEN
    ASM_SIMP_TAC[LH_HEADER_MARK_MASK];
    SUBGOAL_THEN `MAP (lh_eval (k:num->A->bool) w r d) js =
                 MAP (lh_eval k w r (d o (u:num->num))) ts` ASSUME_TAC THENL
     [MATCH_MP_TAC LH_TRACE_INDICES THEN ASM_MESON_TAC[]; ASM_REWRITE_TAC[]]]);;

let LH_MARKED_END = prove
 (`!k:num->A->bool w e m r cap fs ps N J G label q g c u i js a ts d x l.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_marked_scope k w e m r cap fs ps N J G label /\ lh_binders g /\ lh_fits k w r g d /\
    lh_path (lh_derives e m r cap) g x a (lh_sort_tm l) /\
    lh_endpoint_trace e m r cap (lh_derives e m r cap) q fs ps g c u i js a ts
    ==> lh_exposure k w r N J G d (\j. {}) x
          (lh_input_route k (lh_eval k w r) (d o u) [] ts (label i)) 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL LH_SELECTED_END) THEN
  ASM_SIMP_TAC[LH_ALL_SELECTED]);;
