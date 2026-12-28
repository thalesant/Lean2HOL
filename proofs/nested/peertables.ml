(* A single graph indexed by symbols keeps the peers distinct. The
   evaluator's w is fixed throughout. Only G varies. *)
let LH_BANK = new_definition
 `lh_bank (s:lh_symbol#A lh_note->bool) z = {t | (z,t) IN s}`;;

let LH_SIMULTANEOUS = new_definition
 `lh_simultaneous (b:(lh_symbol->A lh_note->bool)->lh_symbol->A lh_note->bool) s =
    {p | SND p IN b (lh_bank s) (FST p)}`;;

let LH_BANK_FLOW = prove
 (`!z. lh_flow (\s:lh_symbol#A lh_note->bool. lh_bank s z)`,
  REWRITE_TAC[LH_FLOW; LH_BANK; IN_ELIM_THM; LH_NEED_IN]);;

let LH_PEER_TABLES = prove
 (`!b:(lh_symbol->A lh_note->bool)->lh_symbol->A lh_note->bool.
    (!z. lh_flow (\s. b (lh_bank s) z)) /\
    (!g. (!z. lh_pure (g z)) ==> !z. lh_pure (b g z))
    ==> let g = lh_bank (lh_tables (lh_simultaneous b)) in
        g = b g /\ (!z. lh_pure (g z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `lh_flow (lh_simultaneous (b:(lh_symbol->A lh_note->bool)->lh_symbol->A lh_note->bool))`
    ASSUME_TAC THENL
   [REWRITE_TAC[LH_FLOW; LH_SIMULTANEOUS; IN_ELIM_THM] THEN
    X_GEN_TAC `y:lh_symbol#A lh_note` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `FST (y:lh_symbol#A lh_note)` o REWRITE_RULE[LH_FLOW]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM(MATCH_MP LH_TABLES_FIXED
     (ASSUME `lh_flow (lh_simultaneous (b:(lh_symbol->A lh_note->bool)->lh_symbol->A lh_note->bool))`))]
    THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[EXTENSION; LH_SIMULTANEOUS; LH_BANK; IN_ELIM_THM];
    REWRITE_TAC[LH_PURE; LH_BANK; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`lh_simultaneous (b:(lh_symbol->A lh_note->bool)->lh_symbol->A lh_note->bool)`;
      `\s:lh_symbol#A lh_note->bool. !z. lh_pure (lh_bank s z)`] LH_TABLES_INDUCT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[LH_BANK; LH_PURE; IN_ELIM_THM; NOT_IN_EMPTY]; ALL_TAC] THEN
      GEN_TAC THEN BETA_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `lh_bank (s:lh_symbol#A lh_note->bool)`) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[LH_SIMULTANEOUS; LH_BANK; LH_PURE; IN_ELIM_THM];
      DISCH_THEN(MP_TAC o SPEC `(z:lh_symbol,t:A lh_note)`) THEN
      ASM_REWRITE_TAC[LH_PURE; LH_BANK; IN_ELIM_THM] THEN MESON_TAC[]]]);;

(* Supply fields in binder order. A finite witness can mention any
   number of fields and any finite part of each one's evidence. *)
let LH_FIELD_NOTES = new_definition
 `lh_field_notes (p:num->A lh_note->bool) l s i =
    if i < l then lh_slice s (l - SUC i) else p (i-l)`;;

let LH_ROW_NOTES = new_definition
 `lh_row_notes (k:num->A->bool) w r N J G d p row (xs:A list) u =
    lh_notes k w r N J G (d xs) (lh_field_notes p (LENGTH xs) u) row`;;

let LH_ROW_FLOW = prove
 (`!k:num->A->bool w r N J G d p row xs:A list.
    lh_flow (lh_row_notes k w r N J G d p row xs)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[LH_ROW_NOTES] THEN MATCH_MP_TAC LH_NOTES_FLOW THEN
  REWRITE_TAC[LH_FLOW_BASE; LH_FIELD_NOTES] THEN GEN_TAC THEN
  ASM_CASES_TAC `i < LENGTH (xs:A list)` THEN ASM_REWRITE_TAC[LH_FLOW_BASE]);;

let LH_ROW_INSTRUCTION = prove
 (`!k:num->A->bool w r N J G:(X->bool)->lh_symbol->A lh_note->bool d p row j s.
    (!z. lh_flow (\v. G v z)) /\ (!i. lh_flow (\v. p v i)) /\ lh_flow s ==>
    lh_flow (\v. lh_read_notes j (s v) (lh_row_notes k w r N J (G v) d (p v) row))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_FLOW_READ THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN REWRITE_TAC[LH_ROW_NOTES] THEN
  MATCH_MP_TAC LH_NOTES_FLOW THEN BETA_TAC THEN ASM_REWRITE_TAC[LH_FIELD_NOTES] THEN
  GEN_TAC THEN ASM_CASES_TAC `i < LENGTH (xs:A list)` THEN ASM_REWRITE_TAC[LH_FLOW_BASE]);;

let LH_ROW_CLEAN = prove
 (`!k:num->A->bool w r N J G d p row j s.
    (!z. lh_pure (G z)) /\ (!i. lh_pure (p i)) /\ lh_pure s
    ==> lh_pure (lh_read_notes j s (lh_row_notes k w r N J G d p row))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_CLEAN_READ THEN
  ASM_REWRITE_TAC[LH_ROW_NOTES] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_CLEAN_NOTES THEN EXISTS_TAC `[]:num list` THEN
  SUBGOAL_THEN `!t. lh_absent [] t` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_ABSENT; MEM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN REWRITE_TAC[LH_FIELD_NOTES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LH_SLICE; LH_PURE; IN_ELIM_THM] THEN
  ASM_MESON_TAC[LH_PURE; SND]);;

let LH_GENERATED_ROW = prove
 (`!k:num->A->bool w r N J G d p us vs peers rows i j xs s.
    EL i rows = lh_row_body us vs peers i ==>
    lh_read_notes j (lh_build_notes j xs s)
       (lh_row_notes k w r N J G d p (EL i rows)) =
    lh_notes k w r N J G (d xs) (lh_field_notes p (LENGTH xs) s)
       (lh_row_body us vs peers i)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_READ_BUILD; LH_ROW_FLOW] THEN
  REWRITE_TAC[LH_ROW_NOTES]);;
