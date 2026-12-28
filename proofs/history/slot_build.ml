(* Remove the parameters. The constructor tag and ordinary field vector
   are fixed. Each written field gets its own evidence, even at duplicates. *)
let LH_SLOT_VECTOR = new_definition
 `lh_slot_vector (us:(A lh_note->bool)list) =
    {q | FST q < LENGTH us /\ SND q IN EL (FST q) us}`;;

let LH_SLOT_SLICE = prove
 (`!us:(A lh_note->bool)list i. i < LENGTH us ==>
    lh_slice (lh_slot_vector us) i = EL i us`,
  SIMP_TAC[LH_SLOT_VECTOR; LH_SLICE; EXTENSION; IN_ELIM_THM]);;

let LH_SLOT_MAP = prove
 (`!xs R:lh_term->A lh_note->bool.
    lh_slot_vector (MAP R xs) = lh_vector_notes R xs`,
  REWRITE_TAC[LH_SLOT_VECTOR; LH_VECTOR_NOTES; EXTENSION; IN_ELIM_THM; LENGTH_MAP] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `FST (x:num#A lh_note) < LENGTH (xs:lh_term list)` THEN
  ASM_SIMP_TAC[EL_MAP]);;

let LH_SLOT_BUILD = new_definition
 `lh_slot_build j m (xs:A list) p =
    let ys = lh_after m (REVERSE xs) in
    lh_build_notes j ys
      {q | FST q < LENGTH ys /\ SND q IN p (LENGTH ys - SUC (FST q))}`;;

let LH_SLOT_BUILD_FLOW = prove
 (`!j m xs:A list p:(X->bool)->num->A lh_note->bool.
    (!i. lh_flow (\s. p s i)) ==> lh_flow (\s. lh_slot_build j m xs (p s))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_SLOT_BUILD; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC LH_FLOW_BUILD THEN REWRITE_TAC[LH_FLOW; IN_ELIM_THM] THEN
  GEN_TAC THEN MATCH_MP_TAC LH_NEED_GUARD THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_FLOW]) THEN ASM_REWRITE_TAC[]);;

let LH_SLOT_BUILD_CLEAN = prove
 (`!j m xs:A list p. (!i. lh_pure (p i)) ==> lh_pure (lh_slot_build j m xs p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_SLOT_BUILD; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC LH_CLEAN_BUILD THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[LH_PURE]);;

let LH_SLOT_LENGTH = prove
 (`!xs:A list us N. ALL2 (lh_admissible N) xs us ==> LENGTH xs = LENGTH us`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2; LENGTH] THEN
  ASM_MESON_TAC[]);;

let LH_SLOT_APPEND = prove
 (`!ps:A list us xs vs N.
    ALL2 (lh_admissible N) ps us /\ ALL2 (lh_admissible N) xs vs ==>
    ALL2 (lh_admissible N) (APPEND ps xs) (APPEND us vs)`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2; APPEND] THEN
  ASM_MESON_TAC[]);;

let LH_SLOT_BUILD_CALL = prove
 (`!N:A->bool j ps xs us vs.
    ALL2 (lh_admissible N) ps us /\ ALL2 (lh_admissible N) xs vs ==>
    lh_asks (APPEND ps xs) (APPEND us vs)
      (lh_curry_notes N (lh_slot_build j (LENGTH ps)) [] (\i. {}) (LENGTH (APPEND ps xs))) =
    lh_build_notes j xs (lh_slot_vector vs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (xs:A list) = LENGTH (vs:(A lh_note->bool)list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_SLOT_LENGTH]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_input_flow (lh_slot_build j (LENGTH (ps:A list)):A list->
    (num->A lh_note->bool)->A lh_note->bool)` ASSUME_TAC THENL
   [SIMP_TAC[LH_INPUT_FLOW; LH_SLOT_BUILD_FLOW]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_CURRY_ASKS; LH_SLOT_APPEND; APPEND_NIL] THEN
  ASM_REWRITE_TAC[LH_SLOT_BUILD; LET_DEF; LET_END_DEF; REVERSE_REVERSE;
    LH_AFTER_APPEND; LH_SLOT_VECTOR] THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; LH_ROW_VALUES; LENGTH_APPEND] THEN
  X_GEN_TAC `q:num#A lh_note` THEN ASM_CASES_TAC `FST(q:num#A lh_note) < LENGTH (vs:(A lh_note->bool)list)` THEN
  ASM_SIMP_TAC[ARITH_RULE `i < n ==> n-SUC i < m+n`;
    ARITH_RULE `i < n ==> (m+n)-SUC(n-SUC i) = m+i`;
    EL_APPEND; ARITH_RULE `~(m+i < m)`; ADD_SUB2]);;
