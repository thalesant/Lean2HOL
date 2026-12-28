(* Provisional direct codes. At an original view, the fixed arguments
   are variables. At private views, descriptors for restoration must
   evaluate the fixed terms in the original scope (see descriptors.ml). *)
let LH_EXPANDED_CODE = new_definition
 `lh_expanded_code (k:num->A->bool) w e m r cap wide ps h vs d =
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let l = lh_leval r h and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    if l = 0 then lh_pred_header k ev d (lh_row_range vs) rows (lh_row_index vs) result
    else let b = lh_original_label k l r vs in
         let args = \i. MAP (ev d) (lh_fixed_args (EL i vs)) in
         let tab = lh_ordered_table wide (\i j. FST (pick i j)) in
         lh_direct_header k l ev d b tab (lh_row_range vs) rows
           (lh_row_index vs) result (lh_row_tag vs) (lh_original_desc k l b args)`;;

let LH_EXPANDED_CLASS = prove
 (`!k:num->A->bool w e m r cap wide ps h vs d q.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e (APPEND e (lh_permit r (lh_headers m wide))) m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs
    ==> lh_expanded_code k w e m r cap wide ps h vs d q IN lh_class k (lh_leval r h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `APPEND e (lh_permit r (lh_headers m wide))`;`m:num`;`r:num->num`;`cap:num`;
    `wide:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`] in
  REWRITE_TAC[LH_EXPANDED_CODE; LET_DEF; LET_END_DEF] THEN COND_CASES_TAC THENL
   [MP_TAC(ISPECL args LH_COMPILED_PREDICATE);
    MP_TAC(ISPECL (args @ [`\i:num. MAP (lh_eval (k:num->A->bool) w r d) (lh_fixed_args (EL i vs))`])
        LH_COMPILED_POSITIVE)] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN TRY ASM_ARITH_TAC;
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[]]));;

let LH_EXPANDED_TABLE = new_definition
 `lh_expanded_table (k:num->A->bool) w e m r cap wide ps h vs =
    lh_set_headers k w r m wide (lh_expanded_code k w e m r cap wide ps h vs)`;;

let LH_EXPANDED_LIVE = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_expanded_table k w e m r cap wide ps h vs in
        let f = lh_expanded_code k w e m r cap wide ps h vs in
        lh_agrees (lh_vocab e) w v /\ lh_live k (APPEND e (lh_permit r (lh_headers m wide))) v /\
        (!i xs d ys. i < LENGTH wide /\ lh_walk_fields k w r (\j. lh_star k) ps xs d /\
          lh_index_domain k w r d wide (i,ys) ==>
          lh_run_args k (v (lh_global (lh_name (EL i wide)) (list_of_seq r m)) [])
                        (APPEND xs ys) = f d (i,ys))`,
  REWRITE_TAC[LH_INSTALL; LET_DEF; LET_END_DEF; LH_EXPANDED_TABLE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_REALIZE_HEADERS) THEN
  MAP_EVERY EXISTS_TAC [`cap:num`;`lh_height (HD fs)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_EXPANDED_CLASS THEN ASM_MESON_TAC[LH_LIVE; LH_WIDE_ORDER]);;
