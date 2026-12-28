(* Install only the original declarations, whose arguments are variables.
   Restricting the result function to fs uses the initial component numbers. *)
let LH_ROOT_TABLE = new_definition
 `lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs =
    lh_set_headers k w r m fs (lh_expanded_code k w e m r cap wide ps h vs)`;;

let LH_ROOT_LIVE = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_root_table k w e m r cap fs wide ps h vs in
        let f = lh_expanded_code k w e m r cap wide ps h vs in
        lh_agrees (lh_vocab e) w v /\ lh_live k (APPEND e (lh_permit r (lh_headers m fs))) v /\
        (!i xs d ys. i < LENGTH fs /\ lh_walk_fields k w r (\j. lh_star k) ps xs d /\
          lh_index_domain k w r d fs (i,ys) ==>
          lh_run_args k (v (lh_global (lh_name (EL i fs)) (list_of_seq r m)) [])
                        (APPEND xs ys) = f d (i,ys))`,
  REWRITE_TAC[LH_INSTALL; LET_DEF; LET_END_DEF; LH_ROOT_TABLE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_REALIZE_HEADERS) THEN
  MAP_EVERY EXISTS_TAC [`cap:num`;`lh_height (HD fs)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_EXPANDED_CLASS THEN ASM_MESON_TAC[LH_LIVE; LH_WIDE_ORDER]);;

let LH_ROOT_VIEW = prove
 (`!e m r cap fs ps h ks hits wide vs i.
    lh_expansion e m r cap fs ps h ks hits wide vs /\ i < LENGTH fs
    ==> i < LENGTH vs /\ lh_original_view m ps (EL i fs) (EL i vs)`,
  SUBGOAL_THEN `!as' bs p:lh_family->lh_view->bool. ALL2 p as' bs ==>
    LENGTH as' = LENGTH bs /\ (!i. i < LENGTH as' ==> p (EL i as') (EL i bs))`
  ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2; LENGTH; ARITH_RULE `~(n < 0)`; SUC_INJ] THEN
    GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; LT_SUC] THENL [ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[LH_EXPANSION; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`fs:lh_family list`;`orig:lh_view list`;`lh_original_view m ps`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH (orig:lh_view list)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[EL_APPEND; LENGTH_APPEND] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]]);;
