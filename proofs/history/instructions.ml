(* A single equation at a single symbol, including its numerical tuple.
   There is no common assignment, body shape or arity across keys. *)
let LH_INSTRUCTION = new_definition
 `lh_instruction (b:(lh_symbol->A lh_note->bool)->A lh_note->bool) <=>
    lh_flow (\s. b (lh_bank s)) /\
    (!g. (!z. lh_pure (g z)) ==> lh_pure (b g))`;;

let LH_CONSTANT_INSTRUCTION = prove
 (`!p:A lh_note->bool. lh_pure p ==> lh_instruction (\G. p)`,
  SIMP_TAC[LH_INSTRUCTION; LH_FLOW_BASE]);;

let LH_BUILD_INSTRUCTION = prove
 (`!N:A->bool j m arity. lh_instruction
      (\G. lh_curry_notes N (lh_slot_build j m) [] (\i. {}) arity)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC LH_CONSTANT_INSTRUCTION THEN
  MATCH_MP_TAC LH_CURRY_NOTES_CLEAN THEN SIMP_TAC[LH_SLOT_BUILD_CLEAN; LH_PURE_EMPTY]);;

let LH_QUOT_INSTRUCTION = prove
 (`!N:A->bool j slot. lh_instruction (\G. lh_q_bank N j slot)`,
  SIMP_TAC[LH_CONSTANT_INSTRUCTION; LH_Q_BANK_PURE]);;

let LH_TERM_INSTRUCTION = prove
 (`!k:num->A->bool w r N J d t.
    lh_instruction (\G. lh_notes k w r N J G d (\i. {}) t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_INSTRUCTION] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_NOTES_FLOW THEN REWRITE_TAC[LH_BANK_FLOW; LH_FLOW_BASE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_CLEAN_NOTES THEN EXISTS_TAC `[]:num list` THEN
    ASM_REWRITE_TAC[LH_PURE_EMPTY; LH_NO_EXCEPTIONS]]);;

let LH_ORDINARY_INSTRUCTION = prove
 (`!k:num->A->bool w N J d n vs peers i ns.
    lh_instruction (\G. lh_ordinary_entry k w N J G d n vs peers i ns)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_INSTRUCTION; LH_ORDINARY_ENTRY; LET_DEF; LET_END_DEF;
    LH_SLOT_PEER] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_CURRY_NOTES_FLOW THEN BETA_TAC THEN
    REWRITE_TAC[LH_FLOW_BASE] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_DISPATCH_FLOW THEN
    ASM_REWRITE_TAC[LH_BANK_FLOW];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_CURRY_NOTES_CLEAN THEN
    REWRITE_TAC[LH_PURE_EMPTY] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LH_DISPATCH_CLEAN THEN ASM_REWRITE_TAC[]]);;

let LH_DIRECT_INSTRUCTION = prove
 (`!k:num->A->bool w N J d ns arity h project j fields row.
    lh_instruction (\G. lh_direct_entry k w N J G d ns arity h project j fields row)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_INSTRUCTION; LH_DIRECT_ENTRY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_CURRY_NOTES_FLOW THEN BETA_TAC THEN
    REWRITE_TAC[LH_FLOW_BASE] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_DIRECT_BODY_FLOW THEN
    ASM_REWRITE_TAC[LH_BANK_FLOW];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_CURRY_NOTES_CLEAN THEN
    REWRITE_TAC[LH_PURE_EMPTY] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LH_DIRECT_BODY_PURE THEN ASM_REWRITE_TAC[]]);;
