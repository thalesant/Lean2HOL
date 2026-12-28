(* A registry is a partial function. Missing keys get empty
   observations, even when the set of registered keys is infinite. *)
let LH_PICK_INSTRUCTION = new_definition
 `lh_pick_instruction (R:lh_symbol->((lh_symbol->A lh_note->bool)->A lh_note->bool)->bool) z =
    if ?b. R z b then @b. R z b else (\G. {})`;;

let LH_PICK_RULES = prove
 (`!R:lh_symbol->((lh_symbol->A lh_note->bool)->A lh_note->bool)->bool.
    (!z b. R z b ==> lh_instruction b) /\ (!z a b. R z a /\ R z b ==> a = b)
    ==> (!z. lh_instruction (lh_pick_instruction R z)) /\
        (!z b. R z b ==> lh_pick_instruction R z = b) /\
        (!z. ~(?b. R z b) ==> lh_pick_instruction R z = (\G. {}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_PICK_INSTRUCTION] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN ASM_MESON_TAC[];
      SIMP_TAC[LH_CONSTANT_INSTRUCTION; LH_PURE_EMPTY]];
    REPEAT GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [FIRST_ASSUM(MP_TAC o SELECT_RULE) THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    SIMP_TAC[]]);;

let LH_MIXED_BANK = prove
 (`!R:lh_symbol->((lh_symbol->A lh_note->bool)->A lh_note->bool)->bool.
    (!z b. R z b ==> lh_instruction b) /\ (!z a b. R z a /\ R z b ==> a = b)
    ==> ?G. (!z. lh_pure (G z)) /\ (!z b. R z b ==> G z = b G) /\
            (!z. ~(?b. R z b) ==> G z = {})`,
  GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LH_PICK_RULES) THEN
  MP_TAC(ISPEC `\G z. lh_pick_instruction
    (R:lh_symbol->((lh_symbol->A lh_note->bool)->A lh_note->bool)->bool) z G`
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PEER_TABLES)) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_INSTRUCTION]) THEN ASM_MESON_TAC[];
    SPEC_TAC(`lh_bank (lh_tables (lh_simultaneous
       (\G z. lh_pick_instruction
        (R:lh_symbol->((lh_symbol->A lh_note->bool)->A lh_note->bool)->bool) z G)))`,
       `G:lh_symbol->A lh_note->bool`) THEN
    GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN STRIP_TAC THEN
    EXISTS_TAC `G:lh_symbol->A lh_note->bool` THEN ASM_MESON_TAC[]]);;
