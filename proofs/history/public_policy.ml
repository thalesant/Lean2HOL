let LH_PROJECT_VALUES = new_definition
 `lh_project_values (w:lh_symbol->A list->A) f n a =
    list_of_seq (\i. w (lh_projection f i) [a]) n`;;

let LH_PROJECT_EXPLICIT = prove
 (`!k:num->A->bool w f j xs a.
    oc_sizes k /\ lh_public_node k a f j xs /\
    (!i z. w (lh_projection f i) [z] = lh_select_field k i z)
    ==> lh_project_values w f (LENGTH xs) a = xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_PROJECT_VALUES] THEN
  GEN_REWRITE_TAC I [LIST_EQ] THEN REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
  ASM_MESON_TAC[LH_PUBLIC_NODE_PROJECT]);;

let LH_PROJECT_REBUILT = prove
 (`!k:num->A->bool w r d f n a.
    let E = lh_eval k w r d in
    lh_project_values w f n (E a) = MAP E (list_of_seq (\i. lh_proj_tm f i a) n)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PROJECT_VALUES] THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC I [LIST_EQ] THEN REWRITE_TAC[LENGTH_LIST_OF_SEQ; LENGTH_MAP] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EL_MAP; EL_LIST_OF_SEQ; LENGTH_LIST_OF_SEQ; LH_EVAL]);;

let LH_PROJECT_RECORDS = prove
 (`!k:num->A->bool w r N J G d h f n a.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    lh_direct_records N T (J f) (lh_project_values w f n (E a)) (R a) =
    lh_vector_notes R (list_of_seq (\i. lh_proj_tm f i a) n)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_DIRECT_RECORDS; LH_VECTOR_NOTES;
    LH_PROJECT_VALUES; LENGTH_LIST_OF_SEQ; EXTENSION; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `FST (x:num#A lh_note) < n` THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ; LH_NOTES; LH_EVAL]);;

let LH_NUMERIC_OWNER = new_definition
 `lh_numeric_owner e f <=>
    (lh_present e lh_nat_roles /\ f = lh_id_of e lh_r_nat) \/
    (lh_present e lh_bool_roles /\ f = lh_id_of e lh_r_bool)`;;

let LH_PUBLIC_POLICY = new_definition
 `lh_public_policy (k:num->A->bool) w e J n (v:lh_level) vs peers i ns =
    let a = EL i vs in
    let f = lh_name (lh_owner a) and t = lh_ordinal_row n vs peers i 0 in
    let count = LENGTH (lh_fields (HD (lh_ctors (lh_spec a)))) in
    if ?c. lh_k_guard vs a c then (T,F,0,(\x:A. []),(\x:A. t))
    else if lh_structure_mode e vs i ns then
      (T,T,J f,lh_project_values w f count,(\x:A. t))
    else if lh_numeric_owner e f then
      (T,F,0,lh_node_fields k f,lh_node_row k f n vs peers i)
    else (F,F,0,(\x:A. []),(\x:A. t))`;;

let LH_POLICY_AT = prove
 (`!k:num->A->bool w e J n v vs peers i ns z j.
    let a = EL i vs and c = lh_row_ctor vs z in
    let f = lh_name (lh_owner a) and t = lh_row_body (lh_formals n) vs peers z in
    lh_row_at vs i z j ==>
    lh_public_policy k w e J n v vs peers i ns =
    (if lh_k_guard vs a c then (T,F,0,(\x:A. []),(\x:A. t))
     else if lh_structure_mode e vs i ns then
       (T,T,J f,lh_project_values w f (LENGTH (lh_fields c)),(\x:A. t))
     else if lh_numeric_owner e f then
       (T,F,0,lh_node_fields k f,lh_node_row k f n vs peers i)
     else (F,F,0,(\x:A. []),(\x:A. lh_ordinal_row n vs peers i 0)))`,
  REWRITE_TAC[LH_PUBLIC_POLICY; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP LH_K_MODE_AT) THEN
  ASM_CASES_TAC `LENGTH (lh_ctors (lh_spec (EL i vs))) = 1` THENL
   [MP_TAC(SPECL [`vs:lh_view list`; `i:num`; `z:num`; `j:num`] LH_SOLE_ROW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)] THEN
    SUBGOAL_THEN `lh_ordinal_row n vs peers i 0 = lh_row_body (lh_formals n) vs peers z`
      ASSUME_TAC THENL [MATCH_MP_TAC LH_ORDINAL_AT THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `~lh_k_guard vs (EL i vs) (lh_row_ctor vs z)` ASSUME_TAC THENL
     [REWRITE_TAC[LH_K_GUARD] THEN ASM_MESON_TAC[LENGTH; ONE];
      ASM_REWRITE_TAC[LH_STRUCTURE_MODE; LET_DEF; LET_END_DEF]]]);;
