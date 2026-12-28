(* Choose fields and a generated row by the ordinary major alone.
   Evaluate on the shared tail and the freshly supplied fields. *)
let LH_DIRECT_BODY = new_definition
 `lh_direct_body (k:num->A->bool) w r N J d h project j fields row G xs p =
    let major = HD xs in
    let ys = fields major in
    lh_row_notes k w r N J G
      (lh_row_values (\i. lh_row_values d (REVERSE xs) (SUC h + i)))
      (\i. p (SUC h + i)) (row major) ys (lh_direct_records N project j ys (p 0))`;;

let LH_DIRECT_BODY_FLOW = prove
 (`!k:num->A->bool w r N J d h project j fields row G xs
     p:(X->bool)->num->A lh_note->bool.
    (!z. lh_flow (\s. G s z)) /\ (!i. lh_flow (\s. p s i))
    ==> lh_flow (\s. lh_direct_body k w r N J d h project j fields row (G s) xs (p s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_DIRECT_BODY; LET_DEF; LET_END_DEF;
    LH_ROW_NOTES] THEN MATCH_MP_TAC LH_NOTES_FLOW THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN REWRITE_TAC[LH_FIELD_NOTES] THEN
  ASM_CASES_TAC `i < LENGTH ((fields:A->A list) (HD xs))` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LH_DIRECT_FLOW THEN ASM_REWRITE_TAC[]);;

let LH_NO_EXCEPTIONS = prove
 (`!t. lh_absent [] t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_ABSENT; MEM] THEN MESON_TAC[]);;

let LH_DIRECT_BODY_PURE = prove
 (`!k:num->A->bool w r N J d h project j fields row G xs p.
    (!z. lh_pure (G z)) /\ (!i. lh_pure (p i)) ==>
    lh_pure (lh_direct_body k w r N J d h project j fields row G xs p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_DIRECT_BODY; LET_DEF; LET_END_DEF;
    LH_ROW_NOTES] THEN MATCH_MP_TAC LH_CLEAN_NOTES THEN EXISTS_TAC `[]:num list` THEN
  ASM_REWRITE_TAC[LH_NO_EXCEPTIONS] THEN GEN_TAC THEN REWRITE_TAC[LH_FIELD_NOTES] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[LH_DIRECT_PURE]);;

let LH_DIRECT_ENTRY = new_definition
 `lh_direct_entry (k:num->A->bool) w N J G d ns arity h project j fields row =
    lh_curry_notes N
      (lh_direct_body k w (lh_from_list ns) N J d h project j fields row G)
      [] (\i. {}) arity`;;

let LH_DIRECT_INPUT = prove
 (`!k:num->A->bool w r N J d h project j fields row G.
    lh_input_flow (lh_direct_body k w r N J d h project j fields row G)`,
  REWRITE_TAC[LH_INPUT_FLOW] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_DIRECT_BODY_FLOW THEN ASM_REWRITE_TAC[LH_FLOW_BASE]);;

let LH_DIRECT_CALL = prove
 (`!k:num->A->bool w N J G d ns project j fields row args us ix vs z s.
    let values = APPEND args (APPEND ix [z]) and obs = APPEND us (APPEND vs [s]) in
    ALL2 (lh_admissible N) args us /\ ALL2 (lh_admissible N) ix vs /\
    lh_admissible N z s ==>
    lh_asks values obs
      (lh_direct_entry k w N J G d ns (LENGTH values) (LENGTH ix) project j fields row) =
    lh_row_notes k w (lh_from_list ns) N J G (lh_row_values (lh_row_values d args))
      (lh_row_values (\i. {}) us) (row z) (fields z) (lh_direct_records N project j (fields z) s)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_DIRECT_ENTRY] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_CURRY_ASKS; LH_DIRECT_INPUT; LH_SLOT_APPEND; ALL2; APPEND_NIL] THEN
  SUBGOAL_THEN `LENGTH (vs:(A lh_note->bool)list) = LENGTH (ix:A list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_SLOT_LENGTH]; ALL_TAC] THEN
  MP_TAC(ISPECL [`us:(A lh_note->bool)list`; `vs:(A lh_note->bool)list`;
    `s:A lh_note->bool`; `\i:num. {}:A lh_note->bool`] LH_STACK_DROP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[LH_DIRECT_BODY; LET_DEF; LET_END_DEF; REVERSE_REVERSE; LH_STACK_DROP] THEN
  REWRITE_TAC[APPEND_ASSOC; LH_STACK_MAJOR; REVERSE_APPEND; REVERSE; APPEND; HD]);;
