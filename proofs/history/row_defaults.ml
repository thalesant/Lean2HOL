(* The generated RHS is checked under the shared telescope and the
   constructor fields. Count those binders in the actual source rule. *)
let LH_ROW_INPUT_SCOPE = prove
 (`!e n r cap ps vs v peers z row.
    lh_row_check e n r cap ps vs v peers z row ==>
    let t = lh_row_body (lh_formals n) vs peers z in
    lh_scope ((LENGTH ps + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs z))) t /\
    lh_uscope n t`,
  REWRITE_TAC[LH_ROW_CHECK; LET_DEF; LET_END_DEF; LH_HAS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LH_EQ_SUPPORT) THEN
  REWRITE_TAC[ALL; LH_SCOPED; LH_SHARED; LENGTH_APPEND; LENGTH_MAP; LH_ENUM;
    LENGTH_LIST_OF_SEQ; LH_TREN; LH_TSUB_LENGTH; LH_WIDTH; ADD_ASSOC] THEN MESON_TAC[]);;

let LH_ROW_DEFAULTS = prove
 (`!k:num->A->bool w r N J G d h u q args obs t xs s.
    LENGTH args = LENGTH obs /\ lh_scope (LENGTH args + LENGTH xs) t ==>
    lh_row_notes k w r N J G (lh_row_values (lh_row_values d args))
      (lh_row_values h obs) t xs s =
    lh_row_notes k w r N J G (lh_row_values (lh_row_values u args))
      (lh_row_values q obs) t xs s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_ROW_NOTES] THEN
  MATCH_MP_TAC LH_NOTES_LOCAL THEN EXISTS_TAC `LENGTH (args:A list) + LENGTH (xs:A list)` THEN
  ASM_REWRITE_TAC[LH_ROW_VALUES; LH_FIELD_NOTES] THEN X_GEN_TAC `i:num` THEN
  DISCH_TAC THEN ASM_CASES_TAC `i < LENGTH (xs:A list)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i - LENGTH (xs:A list) < LENGTH (obs:(A lh_note->bool)list)`
    ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

let LH_SLOT_PROGRAM = prove
 (`!k:num->A->bool w r N J G d h u args s n vs peers i xs ev.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    let t = lh_row_body (lh_formals n) vs peers i in
    lh_scope (LENGTH args + LENGTH xs) t ==>
    lh_row_notes k w r N J G (lh_row_values (lh_row_values u (MAP E args)))
      (lh_row_values (\i. {}) (MAP R args)) (lh_inst s t) xs ev =
    lh_peer_program k w r N J G d h args s n vs peers i xs ev`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PEER_PROGRAM;
    GSYM LH_FEED_VALUES; LH_ROW_NOTES; LH_NOTES_INST] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC BINOP_CONV [GSYM LH_ROW_NOTES] THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC LH_ROW_DEFAULTS THEN ASM_REWRITE_TAC[LENGTH_MAP]);;
