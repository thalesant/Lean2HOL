let LH_ROW_MODES = new_definition
 `lh_row_modes (k:num->A->bool) u public w e m r cap p g d vs i z j us a view c
    levels qs xs a' carrier <=>
    let E = lh_eval k w r d and f = lh_name (lh_owner view) in
    let N = lh_role_mask k u public and J = lh_projection_tag public in
    if lh_k_guard vs view c then xs = []
    else if lh_structure_mode public vs i (MAP (lh_leval r) us) then
      J f = lh_cname c /\ ~N (E a') /\
      lh_project_values u f (LENGTH (lh_fields c)) (E a) = MAP E xs /\
      (a = a' \/
       (0 < lh_leval r (lh_lsub (lh_actuals levels) (lh_height (lh_owner view))) /\
        ALL (\sh. sh = lh_plain) (lh_row_shapes vs z) /\
        lh_rebuild e m r cap p g f levels qs a xs carrier /\
        xs = list_of_seq (\i. lh_proj_tm f i a) (LENGTH xs)))
    else if lh_numeric_owner public f then
      a = a' /\ N (E a) /\ ALL N (MAP E xs) /\ lh_public_node k (E a) f j (MAP E xs)
    else a = a' /\ ~N (E a)`;;

let LH_STRUCTURE_MODE_INCLUDES = prove
 (`!old public e vs i ns.
    lh_static old e /\ lh_includes old public /\ lh_structure_mode e vs i ns
    ==> lh_structure_mode public vs i ns`,
  REWRITE_TAC[LH_STRUCTURE_MODE; LET_DEF; LET_END_DEF; LH_STATIC; LH_INCLUDES] THEN
  MESON_TAC[]);;

let LH_ROW_MODES_AT = prove
 (`!k:num->A->bool u public old w e m r cap p g d vs i z j us a view c levels qs xs a' carrier.
    let E = lh_eval k w r d and f = lh_name (lh_owner view) in
    let N = lh_role_mask k u public in
    oc_sizes k /\ lh_register e /\ lh_register public /\ lh_nominal e view /\
    lh_nominal public view /\ lh_nominal old view /\ lh_agrees (lh_vocab old) u w /\
    lh_static old e /\ lh_includes old public /\ lh_ctor_data k u public /\
    lh_row_at vs i z j /\ view = EL i vs /\ c = lh_row_ctor vs z /\
    ALL2 lh_lequiv levels (MAP (lh_lsub (lh_actuals us)) (lh_levels view)) /\
    LENGTH xs = LENGTH (lh_fields c) /\
    lh_major_mode e m r cap p g vs view c (lh_row_shapes vs z) levels qs xs a a' carrier /\
    (0 < lh_dispatch_height (MAP (lh_leval r) us) view ==> lh_public_node k (E a') f j (MAP E xs)) /\
    (N (E a') ==> lh_numeric_owner public f /\ ALL N (MAP E xs) /\ lh_public_node k (E a') f j (MAP E xs)) /\
    (lh_numeric_owner public f ==> N (E a') /\ LENGTH (lh_ctors (lh_spec view)) = 2)
    ==> lh_row_modes k u public w e m r cap p g d vs i z j us a view c levels qs xs a' carrier`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_ROW_MODES] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBST_ALL_TAC(ASSUME `view = EL i (vs:lh_view list)`) THEN
  SUBST_ALL_TAC(ASSUME `c = lh_row_ctor vs z`) THEN
  ASM_CASES_TAC `lh_k_guard vs (EL i vs) (lh_row_ctor vs z)` THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[LH_K_GUARD; LENGTH_EQ_NIL; LENGTH]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:lh_item list`;`vs:lh_view list`;`i:num`;`z:num`;`j:num`;
    `m:num`;`r:num->num`;`cap:num`;`p:lh_goal->bool`;`g:lh_entry list`;
    `us:lh_level list`;`levels:lh_level list`;`qs:lh_term list`;`xs:lh_term list`;
    `a:lh_term`;`a':lh_term`;`carrier:lh_term`]
     (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_MAJOR_MODE_AT)) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP LH_K_MODE_AT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  ASM_CASES_TAC `lh_structure_mode public vs i (MAP (lh_leval r) us)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    SUBGOAL_THEN `a = (a':lh_term)` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[LH_STRUCTURE_MODE_INCLUDES]; COND_CASES_TAC THEN ASM_MESON_TAC[]]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF;LET_END_DEF] LH_STRUCTURE_MODE]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_STRUCTURE_TAG THEN ASM_MESON_TAC[LH_SOLE_ROW];
    ASM_MESON_TAC[ARITH_RULE `~(1 = 2)`]; ALL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `a = (a':lh_term)` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> lhs(concl th) = `LENGTH (xs:lh_term list)`)) THEN
    ONCE_REWRITE_TAC [GSYM (ISPECL [`xs:lh_term list`;`lh_eval (k:num->A->bool) w r d`] LENGTH_MAP)] THEN
    MATCH_MP_TAC LH_PROJECT_EXPLICIT THEN EXISTS_TAC `k:num->A->bool` THEN EXISTS_TAC `j:num` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(MP_TAC o SPEC `lh_owner (EL i vs)` o GEN_REWRITE_RULE I [LH_CTOR_DATA]) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[LH_NOMINAL]; SIMP_TAC[]]]; ALL_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_MAJOR_MODE]) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_REBUILD]) THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> lhs(concl th) = `LENGTH (xs:lh_term list)`)) THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_STRUCTURE_VALUES) THEN
    MAP_EVERY EXISTS_TAC [`old:lh_item list`;`LENGTH (lh_fields c')`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_NOMINAL];
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> lhs(concl th) = `LENGTH (xs:lh_term list)`)) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `xs:lh_term list`)) THEN
    REWRITE_TAC[LENGTH_LIST_OF_SEQ]]);;

let LH_DISPATCH_MASK = prove
 (`!k:num->A->bool raw next bound l a h f j xs.
    let public = lh_record_run [] l and handler = lh_with_roots k next in
    let N = lh_role_mask k (lh_prefix_table k raw handler l) public in
    lh_prefix_ready k raw handler bound l /\
    (if h = 0 then a = lh_star k else lh_public_node k a f j xs)
    ==> (0 < h ==> lh_public_node k a f j xs) /\
        (N a ==> lh_numeric_owner public f /\ ALL N xs /\ lh_public_node k a f j xs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  COND_CASES_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_CLEARANCE)) THEN
    ASM_MESON_TAC[LT_REFL]; DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LH_NUMERIC_OWNER] THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_MASK_OWNER) THEN
    MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`raw:lh_symbol->A`;
      `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
      `bound:num`;`a:A`;`j:num`;`xs:A list`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_MASKED_FIELDS) THEN
    MAP_EVERY EXISTS_TAC [`bound:num`;`a:A`;`f:num`;`j:num`] THEN ASM_REWRITE_TAC[]]);;
