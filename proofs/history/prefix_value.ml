(* Form the complete index product. A telescope may have no legal tuple. *)
let LH_FORM_CLOSE = prove
 (`!es k:num->A->bool w e m r cap g z j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es /\
    (!d. lh_fits k w r (APPEND g es) d ==> lh_eval k w r d z IN lh_class k j)
    ==> ?i. !d. lh_fits k w r g d ==> lh_eval k w r d (lh_close es z) IN lh_class k i`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_CLOSE; ITLIST; APPEND_NIL] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_BINDERS; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`g:lh_entry list`;`a:lh_term`;`t:lh_entry list`] LH_N2_HEAD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `l:num`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`lh_ext g a`;`z:lh_term`;`j:num`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_BINDERS] THEN REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND] THEN
    ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `i:num`)] THEN
  EXISTS_TAC `lh_imax l i` THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[LH_CLOSE; ITLIST; LH_BIND; LH_EVAL] THEN REWRITE_TAC[GSYM LH_CLOSE] THEN
  MATCH_MP_TAC LH_PI_FORM THEN ASM_REWRITE_TAC[LH_TYPED] THEN ASM_MESON_TAC[LH_FITS_EXT]);;

let LH_SPECIAL_VALUE = new_definition
 `lh_special_value (k:num->A->bool) v r ps us qs f =
    lh_curry_telescope k v r (\j. lh_star k) ps
       (\d. lh_eval k v r d (lh_call (lh_name f) us qs))`;;

let LH_SPECIAL_PREFIX = prove
 (`!k:num->A->bool v e sigs m r cap ps us qs f.
    let a = lh_special ps us qs f in
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_realization k v sigs m r cap /\
    lh_binders ps /\ lh_derives e m r cap (lh_ctx ps) /\
    lh_binders (lh_indices a) /\ lh_n2 e m r cap ps (lh_indices a) /\
    lh_k52 sigs m r cap ps us qs f ==>
    lh_special_value k v r ps us qs f IN lh_el k (lh_eval k v r (\j. lh_star k) (lh_header a)) /\
    (!xs d. lh_walk_fields k v r (\j. lh_star k) ps xs d ==>
       lh_run_args k (lh_special_value k v r ps us qs f) xs =
       lh_eval k v r d (lh_call (lh_name f) us qs))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `a = lh_special ps us qs f` THEN
  MP_TAC(ISPECL [`lh_indices a`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`ps:lh_entry list`;
    `lh_sort_tm (lh_height a)`;`SUC (lh_leval r (lh_height a))`] LH_FORM_CLOSE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LH_EVAL; LH_SORT_CLASS]; DISCH_THEN(X_CHOOSE_TAC `i:num`)] THEN
  let args = [`ps:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`[]:lh_entry list`;
    `\d. lh_eval (k:num->A->bool) v r d (lh_call (lh_name f) us qs)`;
    `lh_close (lh_indices a) (lh_sort_tm (lh_height a))`;`i:num`] in
  MP_TAC(ISPECL args LH_TYPED_ABSTRACT) THEN MP_TAC(ISPECL args LH_RUN_TELESCOPE) THEN
  ASM_REWRITE_TAC[LH_N2; APPEND; LH_SPECIAL_VALUE; LH_FITS_EMPTY; LH_HEADER] THEN
  SUBGOAL_THEN `lh_pars a = ps` ASSUME_TAC THENL [EXPAND_TAC "a" THEN REWRITE_TAC[LH_SPECIAL; LH_PARS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[LH_K52_VALUE]; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_K52_VALUE]; ASM_MESON_TAC[]]);;
