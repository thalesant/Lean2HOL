(* Recover semantic arguments from a supplied prefix without imposing
   a typing judgment or a scope test on any of the actual arguments. *)
let LH_TWO_WALK = prove
 (`!k:num->A->bool w r d s m cap u f x y z t.
    lh_supplied_prefix k w (lh_permit s lh_two_out) m r cap d 2 [] [u;f;x;y;z] t
    ==> ?v. lh_walk_fields k w r d (lh_peer_tel [] lh_two_views (lh_succ lh_zero) 0)
           (MAP (lh_eval k w r d) [u;f;x;y;z]) v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_TWO_PREFIXES; LH_PEER_TYPE] THEN
  MP_TAC(ISPECL [`lh_peer_tel [] lh_two_views (lh_succ lh_zero) 0`;
    `k:num->A->bool`;`w:lh_symbol->A list->A`;`w:lh_symbol->A list->A`;
    `r:num->num`;`r:num->num`;`d:num->A`;`d:num->A`;`[]:lh_level list`;
    `(:lh_symbol)`;`lh_peer_result lh_two_views 0`;`[u;f;x;y;z]:lh_term list`;
    `t:lh_term`] LH_SUPPLIED_WALK) THEN
  ANTS_TAC THENL
   [REWRITE_TAC ([LH_AGREES_REFL; LH_BINDERS; LH_SCOPE; LH_USCOPE; LH_PARAMS;
      LH_LVARS; LH_COLLECT; LH_READS; IN_UNIV; UNION_EMPTY; NOT_IN_EMPTY;
      LH_ENTRY_INJ; set_of_list; IMAGE_CLAUSES; UNIONS_0; LT_SUC; LT_0] @ lh_two_generated) THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN REWRITE_TAC[];
    MESON_TAC[]]);;

let LH_TWO_SUPPLY = prove
 (`!k:num->A->bool D w r d s m cap u f x y z t.
    let E = lh_eval k w r d in
    oc_sizes k /\ lh_two_fibres k D /\ lh_two_values k D w /\
    lh_supplied_prefix k w (lh_permit s lh_two_out) m r cap d 2 [] [u;f;x;y;z] t
    ==> E u IN lh_el k (lh_two_mot k D) /\
        E f IN lh_el k (lh_two_branch k D (E u)) /\
        E x IN lh_class k 0 /\ E y IN lh_class k 0 /\
        E z IN lh_el k (lh_run_args k D [E x;E y])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_TWO_VALUES; ARITH_RULE `1 = SUC 0`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_TWO_WALK) THEN
  ASM_SIMP_TAC ([LH_WALK_STEP; CONJUNCT1 LH_WALK_FIELDS; NOT_CONS_NIL;
    LH_EVAL; LH_LEVAL; LH_EL_POINTS; LH_TWO_MOT; LH_TWO_OVER; LH_TWO_BRANCH;
    LH_TWO_PI; LH_RUN_ARGS] @ lh_two_generated) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MATCH_MP_TAC (TAUT `(p <=> q) ==> p ==> q`) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REPEAT(MATCH_MP_TAC LH_PI_CONG THEN ASM_SIMP_TAC[LH_EL_POINTS] THEN
    REPEAT STRIP_TAC) THEN ASM_SIMP_TAC[REWRITE_RULE[LH_RUN_ARGS] LH_TWO_CTOR_LAWS]);;

let LH_TWO_SITE = prove
 (`!s m r cap n l vs peers rows i us ps ls js.
    lh_peer_at (lh_permit s lh_two_out) m r cap n l vs peers rows i us ps ls js
    ==> n = 0 /\ l = lh_succ lh_zero /\ vs = lh_two_views /\ peers = [2] /\
        rows = [lh_row_body [] lh_two_views [2] 0] /\ i = 0 /\
        us = [] /\ ps = [] /\ (?u f. ls = [u;f]) /\ (?x y. js = [x;y])`,
  REWRITE_TAC[LH_PEER_AT; LH_TWO_ENV; MEM; distinctness "lh_item";
    injectivity "lh_item"; LH_ARGUMENTS] THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[LH_TWO_LAYOUT; REWRITE_CONV[LH_TWO_VIEWS; LENGTH] `LENGTH lh_two_views`;
    LT_SUC_LE; LE; LENGTH_EQ_NIL; ARITH_RULE `2 = SUC(SUC 0)`; LH_TWO_LIST] THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LH_TWO_LAYOUT; LH_TWO_FIELDS; LENGTH; LH_TWO_LIST] THEN MESON_TAC[]);;
