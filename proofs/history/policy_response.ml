let LH_EMPTY_SLOTS = prove
 (`!N:A->bool xs us. ALL N xs /\ ALL2 (lh_admissible N) xs us
    ==> lh_slot_vector us = {}`,
  REWRITE_TAC[LH_SLOT_VECTOR; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `FST (x:num#A lh_note)` o MATCH_MP LH_SLOT_AT) THEN
  ASM_MESON_TAC[ALL_EL; LH_SLOT_LENGTH; LH_ADMISSIBLE; NOT_IN_EMPTY]);;

let LH_DIRECT_ROW_STACK = prove
 (`!k:num->A->bool u r N J P d vs i us args obs ix ev a s project j fields row t xs fd.
    LENGTH args = lh_pcount vs + lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs))) /\
    ALL2 (lh_admissible N) args obs /\ ALL2 (lh_admissible N) ix ev /\
    lh_admissible N a s /\ row a = t /\ fields a = xs /\ lh_direct_records N project j xs s = fd
    ==> lh_asks (APPEND args (APPEND ix [a])) (APPEND obs (APPEND ev [s]))
      (lh_direct_entry k u N J P d (MAP (lh_leval r) us)
        (lh_pcount vs + lh_width vs + (LENGTH (lh_indices (lh_spec (EL i vs))) + 1))
        (LENGTH (lh_indices (lh_spec (EL i vs)))) project j fields row) =
      lh_row_notes k u r N J P (lh_row_values (lh_row_values d args))
        (lh_row_values (\i. {}) obs) (lh_inst (lh_actuals us) t) xs fd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`u:lh_symbol->A list->A`;`N:A->bool`;`J:num->num`;
    `P:lh_symbol->A lh_note->bool`;`d:num->A`;`MAP (lh_leval r) us`;`project:bool`;`j:num`;
    `fields:A->A list`;`row:A->lh_term`;`args:A list`;`obs:(A lh_note->bool)list`;`ix:A list`;
    `ev:(A lh_note->bool)list`;`a:A`;`s:A lh_note->bool`] LH_DIRECT_CALL) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LENGTH_APPEND; LENGTH; GSYM ONE; ADD_ASSOC; LH_ROW_ASSIGNMENT]);;

let LH_POLICY_RESPONSE = prove
 (`!k:num->A->bool u r N J P d l bound n v vs peers rows i z j us args obs ix ev a s xs fd.
    let public = lh_record_run [] l in
    let view = EL i vs and c = lh_row_ctor vs z in
    let f = lh_name (lh_owner view) in
    oc_sizes k /\ lh_program lh_catalog bound [] l /\
    MEM (lh_group n v vs peers rows) public /\ lh_row_at vs i z j /\
    LENGTH args = lh_pcount vs + lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec view)) /\
    ALL2 (lh_admissible N) args obs /\ ALL2 (lh_admissible N) ix ev /\
    lh_admissible N a s /\
    (if lh_k_guard vs view c then xs = [] /\ fd = {}
     else if lh_structure_mode public vs i (MAP (lh_leval r) us) then
       lh_project_values u f (LENGTH (lh_fields c)) a = xs /\
       lh_direct_records N T (J f) xs s = fd
     else if lh_numeric_owner public f then lh_public_node k a f j xs /\ fd = {}
     else s = lh_build_notes (lh_cname c) xs fd)
    ==> lh_asks (APPEND args (APPEND ix [a])) (APPEND obs (APPEND ev [s]))
      (lh_group_instruction k u N J d (lh_public_policy k u public J)
         n v vs peers i (MAP (lh_leval r) us) P) =
      lh_row_notes k u r N J P (lh_row_values (lh_row_values d args))
        (lh_row_values (\i. {}) obs)
        (lh_inst (lh_actuals us) (lh_row_body (lh_formals n) vs peers z)) xs fd`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_GROUP_INSTRUCTION] THEN REPEAT GEN_TAC THEN
  REPLICATE_TAC 9 (GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`u:lh_symbol->A list->A`;`lh_record_run [] l`;`J:num->num`;
    `n:num`;`v:lh_level`;`vs:lh_view list`;`peers:num list`;`i:num`;`MAP (lh_leval r) us`;
    `z:num`;`j:num`] (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_POLICY_AT)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  let direct = MATCH_MP_TAC LH_DIRECT_ROW_STACK THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[LH_DIRECT_EMPTY] in
  COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THENL [STRIP_TAC THEN direct; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THENL [STRIP_TAC THEN direct; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`lh_name (lh_owner (EL i vs))`;`n:num`;
      `vs:lh_view list`;`peers:num list`;`i:num`;`a:A`;`j:num`;`xs:A list`;`z:num`] LH_NODE_ROW_AT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN direct;
    DISCH_THEN SUBST_ALL_TAC THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_ROW_STACK) THEN
    MAP_EVERY EXISTS_TAC [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`bound:num`;
      `v:lh_level`;`rows:lh_term list`;`j:num`] THEN ASM_REWRITE_TAC[]]);;

let LH_MAJOR_SLOTS = new_definition
 `lh_major_slots (N:A->bool) J vs a c (x:lh_term) y z xs s us <=>
    lh_k_guard vs a c \/
    (x = y /\ s = lh_mask N z (lh_build_notes (lh_cname c) xs (lh_slot_vector us))) \/
    (~(x = y) /\ lh_direct_records N T (J (lh_name (lh_owner a))) xs s = lh_slot_vector us)`;;

let LH_MODE_RESPONSE = prove
 (`!k:num->A->bool u r P l bound n v vs peers rows i z j us args obs ix ev
    w e m cap p g d a view c levels qs xs a' carrier s fs.
    let public = lh_record_run [] l and E = lh_eval k w r d in
    let N = lh_role_mask k u public and J = lh_projection_tag public in
    oc_sizes k /\ lh_program lh_catalog bound [] l /\
    MEM (lh_group n v vs peers rows) public /\ lh_row_at vs i z j /\
    view = EL i vs /\ c = lh_row_ctor vs z /\
    lh_row_modes k u public w e m r cap p g d vs i z j us a view c levels qs xs a' carrier /\
    LENGTH args = lh_pcount vs + lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec view)) /\
    ALL2 (lh_admissible N) args obs /\ ALL2 (lh_admissible N) ix ev /\
    lh_admissible N (E a) s /\ ALL2 (lh_admissible N) (MAP E xs) fs /\
    lh_major_slots N J vs view c a a' (E a) (MAP E xs) s fs
    ==> lh_asks (APPEND args (APPEND ix [E a])) (APPEND obs (APPEND ev [s]))
      (lh_public_instructions k u public n v vs peers i (MAP (lh_leval r) us) P) =
      lh_row_notes k u r N J P (lh_row_values (lh_row_values (\i. lh_star k) args))
        (lh_row_values (\i. {}) obs)
        (lh_inst (lh_actuals us) (lh_row_body (lh_formals n) vs peers z))
        (MAP E xs) (lh_slot_vector fs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PUBLIC_INSTRUCTIONS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBST_ALL_TAC(ASSUME `view = EL i (vs:lh_view list)`) THEN SUBST_ALL_TAC(ASSUME `c = lh_row_ctor vs z`) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_POLICY_RESPONSE) THEN
  MAP_EVERY EXISTS_TAC [`bound:num`;`rows:lh_term list`;`j:num`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_MAJOR_SLOTS]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ROW_MODES]) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[MAP] THEN
    MATCH_MP_TAC LH_EMPTY_SLOTS THEN
    MAP_EVERY EXISTS_TAC [`lh_role_mask (k:num->A->bool) u (lh_record_run [] l)`;`[]:A list`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MAP]) THEN ASM_REWRITE_TAC[ALL]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
    ASM_CASES_TAC `a = (a':lh_term)` THEN ASM_REWRITE_TAC[LH_MASK] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC LH_DIRECT_RESTORE THEN FIRST_ASSUM ACCEPT_TAC;
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [STRIP_TAC THEN DISCH_TAC THEN ASM_MESON_TAC[LH_EMPTY_SLOTS];
      STRIP_TAC THEN SUBST_ALL_TAC(ASSUME `a = (a':lh_term)`) THEN ASM_REWRITE_TAC[LH_MASK]]]);;
