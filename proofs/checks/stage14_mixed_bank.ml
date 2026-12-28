(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_DIRECT_RECORDS; LH_DIRECT_BODY; LH_DIRECT_ENTRY;
     LH_INSTRUCTION; LH_PICK_INSTRUCTION; LH_DIRECT_EMPTY;
     LH_DIRECT_FLOW; LH_DIRECT_PURE; LH_SLOT_AT;
     LH_DIRECT_RESTORE; LH_DIRECT_BODY_FLOW; LH_NO_EXCEPTIONS;
     LH_DIRECT_BODY_PURE; LH_DIRECT_INPUT; LH_DIRECT_CALL;
     LH_CONSTANT_INSTRUCTION; LH_BUILD_INSTRUCTION; LH_QUOT_INSTRUCTION;
     LH_TERM_INSTRUCTION; LH_ORDINARY_INSTRUCTION; LH_DIRECT_INSTRUCTION;
     LH_PICK_RULES; LH_MIXED_BANK] in
  if List.length results <> 23 || List.length (List.sort_uniq compare results) <> 23
  then failwith "stage 14 mixed_bank inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 mixed_bank result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_DIRECT_EMPTY" LH_DIRECT_EMPTY
    `!N:A->bool j xs s. lh_direct_records N F j xs s = {}`;
  lh_check "LH_DIRECT_FLOW" LH_DIRECT_FLOW
    `!N:A->bool project j xs s:(X->bool)->A lh_note->bool i.
    lh_flow s ==> lh_flow (\v. lh_slice (lh_direct_records N project j xs (s v)) i)`;
  lh_check "LH_DIRECT_PURE" LH_DIRECT_PURE
    `!N:A->bool project j xs s i.
    lh_pure s ==> lh_pure (lh_slice (lh_direct_records N project j xs s) i)`;
  lh_check "LH_SLOT_AT" LH_SLOT_AT
    `!xs:A list us N. ALL2 (lh_admissible N) xs us ==>
    !i. i < LENGTH xs ==> lh_admissible N (EL i xs) (EL i us)`;
  lh_check "LH_DIRECT_RESTORE" LH_DIRECT_RESTORE
    `!N:A->bool j xs us.
    ALL2 (lh_admissible N) xs us ==>
    lh_direct_records N T j xs (lh_build_notes j xs (lh_slot_vector us)) =
    lh_slot_vector us`;
  lh_check "LH_DIRECT_BODY_FLOW" LH_DIRECT_BODY_FLOW
    `!k:num->A->bool w r N J d h project j fields row G xs
     p:(X->bool)->num->A lh_note->bool.
    (!z. lh_flow (\s. G s z)) /\ (!i. lh_flow (\s. p s i))
    ==> lh_flow (\s. lh_direct_body k w r N J d h project j fields row (G s) xs (p s))`;
  lh_check "LH_NO_EXCEPTIONS" LH_NO_EXCEPTIONS
    `!t. lh_absent [] t`;
  lh_check "LH_DIRECT_BODY_PURE" LH_DIRECT_BODY_PURE
    `!k:num->A->bool w r N J d h project j fields row G xs p.
    (!z. lh_pure (G z)) /\ (!i. lh_pure (p i)) ==>
    lh_pure (lh_direct_body k w r N J d h project j fields row G xs p)`;
  lh_check "LH_DIRECT_INPUT" LH_DIRECT_INPUT
    `!k:num->A->bool w r N J d h project j fields row G.
    lh_input_flow (lh_direct_body k w r N J d h project j fields row G)`;
  lh_check "LH_DIRECT_CALL" LH_DIRECT_CALL
    `!k:num->A->bool w N J G d ns project j fields row args us ix vs z s.
    let values = APPEND args (APPEND ix [z]) and obs = APPEND us (APPEND vs [s]) in
    ALL2 (lh_admissible N) args us /\ ALL2 (lh_admissible N) ix vs /\
    lh_admissible N z s ==>
    lh_asks values obs
      (lh_direct_entry k w N J G d ns (LENGTH values) (LENGTH ix) project j fields row) =
    lh_row_notes k w (lh_from_list ns) N J G (lh_row_values (lh_row_values d args))
      (lh_row_values (\i. {}) us) (row z) (fields z) (lh_direct_records N project j (fields z) s)`;
  lh_check "LH_CONSTANT_INSTRUCTION" LH_CONSTANT_INSTRUCTION
    `!p:A lh_note->bool. lh_pure p ==> lh_instruction (\G. p)`;
  lh_check "LH_BUILD_INSTRUCTION" LH_BUILD_INSTRUCTION
    `!N:A->bool j m arity. lh_instruction
      (\G. lh_curry_notes N (lh_slot_build j m) [] (\i. {}) arity)`;
  lh_check "LH_QUOT_INSTRUCTION" LH_QUOT_INSTRUCTION
    `!N:A->bool j slot. lh_instruction (\G. lh_q_bank N j slot)`;
  lh_check "LH_TERM_INSTRUCTION" LH_TERM_INSTRUCTION
    `!k:num->A->bool w r N J d t.
    lh_instruction (\G. lh_notes k w r N J G d (\i. {}) t)`;
  lh_check "LH_ORDINARY_INSTRUCTION" LH_ORDINARY_INSTRUCTION
    `!k:num->A->bool w N J d n vs peers i ns.
    lh_instruction (\G. lh_ordinary_entry k w N J G d n vs peers i ns)`;
  lh_check "LH_DIRECT_INSTRUCTION" LH_DIRECT_INSTRUCTION
    `!k:num->A->bool w N J d ns arity h project j fields row.
    lh_instruction (\G. lh_direct_entry k w N J G d ns arity h project j fields row)`;
  lh_check "LH_PICK_RULES" LH_PICK_RULES
    `!R:lh_symbol->((lh_symbol->A lh_note->bool)->A lh_note->bool)->bool.
    (!z b. R z b ==> lh_instruction b) /\ (!z a b. R z a /\ R z b ==> a = b)
    ==> (!z. lh_instruction (lh_pick_instruction R z)) /\
        (!z b. R z b ==> lh_pick_instruction R z = b) /\
        (!z. ~(?b. R z b) ==> lh_pick_instruction R z = (\G. {}))`;
  lh_check "LH_MIXED_BANK" LH_MIXED_BANK
    `!R:lh_symbol->((lh_symbol->A lh_note->bool)->A lh_note->bool)->bool.
    (!z b. R z b ==> lh_instruction b) /\ (!z a b. R z a /\ R z b ==> a = b)
    ==> ?G. (!z. lh_pure (G z)) /\ (!z b. R z b ==> G z = b G) /\
            (!z. ~(?b. R z b) ==> G z = {})`;;
