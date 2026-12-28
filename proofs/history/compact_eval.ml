let LH_REBASE_ARGS = prove
 (`!ts s r k:num->A->bool w v. lh_agrees s w v /\ ALL (lh_reads s r) ts ==>
    !d i. lh_index_at (lh_eval k w r) d i ts = lh_index_at (lh_eval k v r) d i ts`,
  REWRITE_TAC[LH_INDEX_AT; PAIR_EQ; GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[LH_EVAL_AGREE]);;

let LH_REBASE_INPUTS = prove
 (`!ds s r k:num->A->bool w v. lh_agrees s w v /\ ALL (lh_reads s r) ds ==>
     !d b. lh_samples k (lh_eval k w r) d ds = lh_samples k (lh_eval k v r) d ds /\
           lh_input_product k (lh_eval k w r) d ds b = lh_input_product k (lh_eval k v r) d ds b /\
           lh_curry_inputs k (lh_eval k w r) d ds b = lh_curry_inputs k (lh_eval k v r) d ds b /\
           (lh_input_types k (lh_eval k w r) d ds b <=> lh_input_types k (lh_eval k v r) d ds b)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; LH_SAMPLES; LH_INPUT_PRODUCT; LH_CURRY_INPUTS; LH_INPUT_TYPES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
    [`s:lh_symbol->bool`;`r:num->num`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!d. lh_eval (k:num->A->bool) w r d h = lh_eval k v r d h` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_EVAL_AGREE]; ASM_REWRITE_TAC[]]);;

let LH_REBASE_SLOTS = prove
 (`!slots s r k:num->A->bool w v. lh_agrees s w v /\ ALL (lh_slot_reads s r) slots ==>
    !d j x y b ys.
      lh_choices k (lh_eval k w r) d slots = lh_choices k (lh_eval k v r) d slots /\
      lh_ports k (lh_eval k w r) d slots j x = lh_ports k (lh_eval k v r) d slots j x /\
      lh_port_target k (lh_eval k w r) d slots j x y = lh_port_target k (lh_eval k v r) d slots j x y /\
      (lh_wired k (lh_eval k w r) d slots j x b <=> lh_wired k (lh_eval k v r) d slots j x b) /\
      (lh_actual_fields k (lh_eval k w r) d slots j x b ys <=>
       lh_actual_fields k (lh_eval k v r) d slots j x b ys)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_CHOICES; LH_PORTS; LH_PORT_TARGET; LH_WIRED; LH_ACTUAL_FIELDS]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[ALL; LH_SLOT_READS; LH_CHOICES; LH_PORTS; LH_PORT_TARGET; LH_WIRED;
    LH_ACTUAL_FIELDS; LH_SLOT_CASE; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s:lh_symbol->bool`;`r:num->num`;`k:num->A->bool`;
    `w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`]) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [FIRST_ASSUM(fun th -> FIRST_ASSUM(fun u ->
      ASSUME_TAC(MATCH_MP LH_EVAL_AGREE (CONJ th u)))) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`a1:lh_term list`;`s:lh_symbol->bool`;`r:num->num`;`k:num->A->bool`;
       `w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`] LH_REBASE_INPUTS) THEN
    MP_TAC(ISPECL [`a2:lh_term list`;`s:lh_symbol->bool`;`r:num->num`;`k:num->A->bool`;
       `w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`] LH_REBASE_ARGS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]]);;
