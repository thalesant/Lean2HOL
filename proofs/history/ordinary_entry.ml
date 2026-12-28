(* The entry can depend on the numerical tuple, never on the syntax
   of its caller's actuals. Its application gives the instantiated row. *)
let LH_ORDINARY_ENTRY = new_definition
 `lh_ordinary_entry (k:num->A->bool) w N J G d n vs peers i ns =
    let h = LENGTH (lh_indices (lh_spec (EL i vs))) in
    lh_curry_notes N
      (lh_slot_peer k w (lh_from_list ns) N J d h
         (lh_permitted_tag vs i) (lh_tag_row n vs peers i) G)
      [] (\i. {}) (lh_pcount vs + lh_width vs + (h + 1))`;;

let LH_HISTORY_ROW_STACK = prove
 (`!k:num->A->bool w r N J G d l cap n v vs peers rows i z j us args obs ix ev a xs s.
    let c = lh_cname (lh_row_ctor vs z) in
    let major = lh_build_notes c xs s in
    lh_program lh_catalog cap [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ lh_row_at vs i z j /\
    LENGTH args = lh_pcount vs + lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs))) /\
    ALL2 (lh_admissible N) args obs /\ ALL2 (lh_admissible N) ix ev /\
    lh_admissible N a major ==>
    lh_asks (APPEND args (APPEND ix [a])) (APPEND obs (APPEND ev [major]))
      (lh_ordinary_entry k w N J G d n vs peers i (MAP (lh_leval r) us)) =
    lh_row_notes k w r N J G (lh_row_values (lh_row_values d args))
      (lh_row_values (\i. {}) obs)
      (lh_inst (lh_actuals us) (lh_row_body (lh_formals n) vs peers z)) xs s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`cap:num`;
     `n:num`;`v:lh_level`;`vs:lh_view list`;`peers:num list`;
     `rows:lh_term list`;`i:num`;`z:num`;`j:num`] LH_HISTORY_TAG_ROW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `lh_from_list (MAP (lh_leval r) us)`;`N:A->bool`;`J:num->num`;`d:num->A`;
    `lh_permitted_tag vs i`;`lh_tag_row n vs peers i`;`G:lh_symbol->A lh_note->bool`;
    `args:A list`;`obs:(A lh_note->bool)list`;`ix:A list`;`ev:(A lh_note->bool)list`;
    `a:A`;`lh_cname (lh_row_ctor vs z)`;`xs:A list`;`s:num#A lh_note->bool`]
    LH_SLOT_PEER_CALL) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_ORDINARY_ENTRY; LENGTH_APPEND;
    LENGTH; LH_ROW_ASSIGNMENT; ADD_ASSOC; ARITH_RULE `1 = SUC 0`]);;

let LH_ORDINARY_ENTRY_FLOW = prove
 (`!k:num->A->bool w N J G:(X->bool)->lh_symbol->A lh_note->bool d n vs peers i ns.
    (!z. lh_flow (\s. G s z)) ==>
    lh_flow (\s. lh_ordinary_entry k w N J (G s) d n vs peers i ns)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LH_ORDINARY_ENTRY; LET_DEF; LET_END_DEF; LH_SLOT_PEER] THEN
  MATCH_MP_TAC LH_CURRY_NOTES_FLOW THEN REWRITE_TAC[LH_FLOW_BASE] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_DISPATCH_FLOW THEN ASM_REWRITE_TAC[]);;

let LH_ORDINARY_ENTRY_CLEAN = prove
 (`!k:num->A->bool w N J G d n vs peers i ns.
    (!z. lh_pure (G z)) ==> lh_pure (lh_ordinary_entry k w N J G d n vs peers i ns)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LH_ORDINARY_ENTRY; LET_DEF; LET_END_DEF; LH_SLOT_PEER] THEN
  MATCH_MP_TAC LH_CURRY_NOTES_CLEAN THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_DISPATCH_CLEAN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LH_PURE; NOT_IN_EMPTY]]);;
