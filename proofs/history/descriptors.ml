(* Compact field expressions live in w. A copied owner's descriptor
   uses the fixed argument list evaluated in the original header table v. *)
let LH_DESCRIPTOR_CODE = new_definition
 `lh_descriptor_code (k:num->A->bool) w v e m r cap wide ps h vs d =
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let l = lh_leval r h and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    if l = 0 then lh_pred_header k ev d (lh_row_range vs) rows (lh_row_index vs) result
    else let b = lh_original_label k l r vs in
         let args = \i. MAP (lh_eval k v r d) (lh_fixed_args (EL i vs)) in
         let tab = lh_ordered_table wide (\i j. FST (pick i j)) in
         lh_direct_header k l ev d b tab (lh_row_range vs) rows
           (lh_row_index vs) result (lh_row_tag vs) (lh_original_desc k l b args)`;;

let LH_DESCRIPTOR_CLASS = prove
 (`!k:num->A->bool w v e m r cap wide ps h vs d q.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e (APPEND e (lh_permit r (lh_headers m wide))) m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs
    ==> lh_descriptor_code k w v e m r cap wide ps h vs d q IN lh_class k (lh_leval r h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `APPEND e (lh_permit r (lh_headers m wide))`;`m:num`;`r:num->num`;`cap:num`;
    `wide:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`] in
  REWRITE_TAC[LH_DESCRIPTOR_CODE; LET_DEF; LET_END_DEF] THEN COND_CASES_TAC THENL
   [MP_TAC(ISPECL args LH_COMPILED_PREDICATE);
    MP_TAC(ISPECL (args @ [`\i:num. MAP (lh_eval (k:num->A->bool) v r d) (lh_fixed_args (EL i vs))`])
        LH_COMPILED_POSITIVE)] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN TRY ASM_ARITH_TAC;
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[]]));;


let LH_DESCRIPTOR_ROOT = prove
 (`!k:num->A->bool w v e m r cap fs ps h ks hits wide vs d i ys.
    lh_expansion e m r cap fs ps h ks hits wide vs /\ i < LENGTH fs ==>
    lh_descriptor_code k w v e m r cap wide ps h vs d (i,ys) =
    lh_expanded_code k w e m r cap wide ps h vs d (i,ys)`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LH_ROOT_VIEW) THEN
  SUBGOAL_THEN `lh_fixed_args (EL i vs) = lh_vars (LENGTH (ps:lh_entry list)) 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_ORIGINAL_VIEW; LH_FIXED_ARGS]; ALL_TAC] THEN
  REWRITE_TAC[LH_DESCRIPTOR_CODE; LH_EXPANDED_CODE; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LH_DIRECT_HEADER; LH_ORIGINAL_DESC; FST; SND;
    LH_VARS; GSYM MAP_REVERSE; MAP_LIST_OF_SEQ; o_DEF; LH_EVAL]);;

let LH_DESCRIPTOR_EL = prove
 (`!k:num->A->bool w v e m r cap wide ps h vs d q.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e (APPEND e (lh_permit r (lh_headers m wide))) m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs
    ==> lh_el k (lh_descriptor_code k w v e m r cap wide ps h vs d q) =
        lh_el k (lh_expanded_code k w e m r cap wide ps h vs d q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `APPEND e (lh_permit r (lh_headers m wide))`;`m:num`;`r:num->num`;`cap:num`;
    `wide:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`] in
  REWRITE_TAC[LH_DESCRIPTOR_CODE; LH_EXPANDED_CODE; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL (args @ [`\i:num. MAP (lh_eval (k:num->A->bool) v r d) (lh_fixed_args (EL i vs))`])
        LH_COMPILED_POSITIVE) THEN
  MP_TAC(ISPECL (args @ [`\i:num. MAP (lh_eval (k:num->A->bool) w r d) (lh_fixed_args (EL i vs))`])
        LH_COMPILED_POSITIVE) THEN
  SUBGOAL_THEN `0 < lh_leval r h` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[]);;
