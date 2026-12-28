(* One ordinary component. The caller chooses the assignment for this
   key, its permitted public tags and the generated row for each tag. *)
let LH_SLOT_PEER = new_definition
 `lh_slot_peer (k:num->A->bool) w r N J d h tags row G =
    lh_dispatch k w r N J (\xs. F) (\xs. lh_var 0)
      (\xs i. lh_row_values d (REVERSE xs) (SUC h + i))
      (\xs i. SUC h + i) (\xs. tags) (\xs. row) G`;;

let LH_SLOT_PEER_BODY = prove
 (`!k:num->A->bool w r N J d h tags row G xs p.
    lh_slot_peer k w r N J d h tags row G xs p =
    {t | ?j. tags j /\ t IN lh_stack_read k w r N J G h j (row j)
                             (lh_row_values d (REVERSE xs)) p}`,
  REWRITE_TAC[LH_SLOT_PEER; LH_DISPATCH; LH_STACK_READ; o_DEF]);;

let LH_SLOT_PEER_FLOW = prove
 (`!k:num->A->bool w r N J d h tags row G.
    lh_input_flow (lh_slot_peer k w r N J d h tags row G)`,
  REWRITE_TAC[LH_INPUT_FLOW; LH_SLOT_PEER] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_DISPATCH_FLOW THEN ASM_REWRITE_TAC[LH_FLOW_BASE]);;

let LH_READ_TAG = prove
 (`!i j xs:A list s b t.
    t IN lh_read_notes i (lh_build_notes j xs s) b ==> i = j`,
  REWRITE_TAC[LH_READ_NOTES; IN_ELIM_THM] THEN MESON_TAC[LH_IN_BUILD]);;

let LH_SLOT_PEER_SELECT = prove
 (`!k:num->A->bool w r N J d h tags row G xs p j ys s.
    tags j /\ p 0 = lh_build_notes j ys s ==>
    lh_slot_peer k w r N J d h tags row G xs p =
    lh_stack_read k w r N J G h j (row j) (lh_row_values d (REVERSE xs)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_SLOT_PEER_BODY; EXTENSION; IN_ELIM_THM; LH_STACK_READ] THEN
  X_GEN_TAC `t:A lh_note` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `i:num = j` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP LH_READ_TAG); ASM_REWRITE_TAC[]];
    DISCH_TAC THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]]);;

let LH_SLOT_PEER_CALL = prove
 (`!k:num->A->bool w r N J d tags row G args us ix vs z j xs s.
    let major = lh_build_notes j xs s in
    let values = APPEND args (APPEND ix [z])
    and records = APPEND us (APPEND vs [major]) in
    tags j /\ ALL2 (lh_admissible N) args us /\ ALL2 (lh_admissible N) ix vs /\
    lh_admissible N z major ==>
    lh_asks values records
      (lh_curry_notes N (lh_slot_peer k w r N J d (LENGTH ix) tags row G)
                      [] (\i. {}) (LENGTH values)) =
    lh_row_notes k w r N J G (lh_row_values (lh_row_values d args))
      (lh_row_values (\i. {}) us) (row j) xs s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_CURRY_ASKS; LH_SLOT_PEER_FLOW; LH_SLOT_APPEND; ALL2; APPEND_NIL] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
   `lh_stack_read (k:num->A->bool) w r N J G (LENGTH (ix:A list)) j (row j)
      (lh_row_values d (REVERSE (REVERSE (APPEND args (APPEND ix [z])))))
      (lh_row_values (\i. {}) (APPEND us (APPEND vs [lh_build_notes j xs s])))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LH_SLOT_PEER_SELECT THEN
    MAP_EVERY EXISTS_TAC [`xs:A list`;`s:num#A lh_note->bool`] THEN
    ASM_REWRITE_TAC[APPEND_ASSOC; LH_STACK_MAJOR];
    REWRITE_TAC[REVERSE_REVERSE] THEN MATCH_MP_TAC LH_STACK_RESPONSE THEN
    ASM_MESON_TAC[LH_SLOT_LENGTH]]);;
