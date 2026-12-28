(* Ordinary fields and their evidence are stored in public order.
   A row body instead numbers its innermost binder zero. *)
let LH_VECTOR_NOTES = new_definition
 `lh_vector_notes (p:lh_term->A lh_note->bool) xs =
    {q | FST q < LENGTH xs /\ SND q IN p (EL (FST q) xs)}`;;

let LH_SLICE_VECTOR = prove
 (`!p:lh_term->A lh_note->bool xs i. i < LENGTH xs ==>
    lh_slice (lh_vector_notes p xs) i = p (EL i xs)`,
  SIMP_TAC[LH_SLICE; LH_VECTOR_NOTES; EXTENSION; IN_ELIM_THM]);;

let LH_REVERSE_AT = prove
 (`!xs:A list i. i < LENGTH xs ==> EL i (REVERSE xs) = EL (LENGTH xs - SUC i) xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT; REVERSE; EL_APPEND; LENGTH_REVERSE] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `SUC n - SUC i = n - i`] THEN
    SUBGOAL_THEN `LENGTH (t:A list) - i = SUC (LENGTH t - SUC i)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[EL; TL]];
    SUBGOAL_THEN `i = LENGTH (t:A list)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[SUB_REFL; EL; HD]]]);;

let LH_ROW_VALUES = new_definition
 `lh_row_values (d:num->A) xs i =
    if i < LENGTH xs then EL (LENGTH xs - SUC i) xs else d (i - LENGTH xs)`;;

let LH_FEED_VALUES = prove
 (`!xs g f:lh_term->A.
    lh_row_values (f o g) (MAP f xs) = f o lh_feed g xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; LH_ROW_VALUES; LENGTH_MAP; o_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[LH_FEED_AT; LH_REVERSE_AT; EL_MAP; ARITH_RULE `i < n ==> n - SUC i < n`];
    MP_TAC(SPECL [`xs:lh_term list`;`g:num->lh_term`;`x - LENGTH (xs:lh_term list)`]
      LH_FEED_TAIL) THEN ASM_SIMP_TAC[ARITH_RULE `~(i < n) ==> n + (i-n) = i`]]);;

let LH_FEED_NOTES = prove
 (`!xs g p:lh_term->A lh_note->bool.
    lh_field_notes (p o g) (LENGTH xs) (lh_vector_notes p xs) = p o lh_feed g xs`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[LH_FIELD_NOTES; o_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[LH_FEED_AT; LH_REVERSE_AT; LH_SLICE_VECTOR; ARITH_RULE `i < n ==> n - SUC i < n`];
    MP_TAC(SPECL [`xs:lh_term list`;`g:num->lh_term`;`x - LENGTH (xs:lh_term list)`]
      LH_FEED_TAIL) THEN ASM_SIMP_TAC[ARITH_RULE `~(i < n) ==> n + (i-n) = i`]]);;

let LH_OPEN_ROW = prove
 (`!k:num->A->bool w r N J G d p args xs row.
    lh_row_notes k w r N J G
       (lh_row_values (lh_eval k w r d o lh_feed lh_var args))
       (lh_notes k w r N J G d p o lh_feed lh_var args) row
       (MAP (lh_eval k w r d) xs) (lh_vector_notes (lh_notes k w r N J G d p) xs) =
    lh_notes k w r N J G d p (lh_open_many (APPEND args xs) row)`,
  REWRITE_TAC[LH_ROW_NOTES; LENGTH_MAP; LH_OPEN_MANY; LH_NOTES_SUB; LH_FEED_APPEND;
     LH_FEED_VALUES; LH_FEED_NOTES]);;

let LH_PROJECTION_RECORDS = prove
 (`!j i f:lh_term->A xs p.
    i < LENGTH xs ==>
    lh_select_notes j i (lh_build_notes j (MAP f xs) (lh_vector_notes p xs)) = p (EL i xs)`,
  SIMP_TAC[LH_SELECT_BUILD; LH_SLICE_VECTOR]);;

let LH_PROJECTION_VECTOR = prove
 (`!j xs:A list s.
    (!q. q IN s ==> FST q < LENGTH xs) ==>
    {q | FST q < LENGTH xs /\
         SND q IN lh_select_notes j (FST q) (lh_build_notes j xs s)} = s`,
  REWRITE_TAC[LH_SELECT_BUILD; LH_SLICE; EXTENSION; IN_ELIM_THM; PAIR] THEN MESON_TAC[]);;

let LH_STRUCTURE_ROW = prove
 (`!k:num->A->bool w r N J G d p t j xs s.
    (!q. q IN s ==> FST q < LENGTH xs) ==>
    lh_row_notes k w r N J G d p t xs
      {q | FST q < LENGTH xs /\ SND q IN lh_select_notes j (FST q) (lh_build_notes j xs s)} =
    lh_read_notes j (lh_build_notes j xs s) (lh_row_notes k w r N J G d p t)`,
  SIMP_TAC[LH_PROJECTION_VECTOR; LH_READ_BUILD; LH_ROW_FLOW]);;

let LH_FIELDLESS_ROW = prove
 (`!k:num->A->bool w r N J G d p t j.
    lh_read_notes j (lh_build_notes j [] {}) (lh_row_notes k w r N J G d p t) =
    lh_notes k w r N J G (d []) p t`,
  REPEAT GEN_TAC THEN SIMP_TAC[LH_READ_BUILD; LH_ROW_FLOW] THEN REWRITE_TAC[LH_ROW_NOTES; LENGTH] THEN
  SUBGOAL_THEN `lh_field_notes (p:num->A lh_note->bool) 0 {} = p` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LH_FIELD_NOTES; LT; ARITH_RULE `n - 0 = n`]; REFL_TAC]);;

let LH_QUOTIENT_ROW = prove
 (`!j x:A u a.
    lh_read_notes j (lh_build_notes j [x] (IMAGE (\t. 0,t) u))
      (\xs s. lh_ask a (HD xs) (lh_slice s 0)) = lh_ask a x u`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`j:num`;`[x:A]`;`IMAGE (\t:A lh_note. 0,t) u`;
    `\xs:A list s:num#A lh_note->bool. lh_ask a (HD xs) (lh_slice s 0)`] LH_READ_BUILD) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN MATCH_MP_TAC LH_FLOW_ASK THEN REWRITE_TAC[LH_FLOW_BASE];
    REWRITE_TAC[HD] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; LH_SLICE; IN_ELIM_THM; IN_IMAGE; PAIR_EQ] THEN MESON_TAC[]]);;
