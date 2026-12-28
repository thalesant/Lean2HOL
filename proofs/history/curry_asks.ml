(* Observations applied in written order. Admissibility includes the
   length check. The caller handles masks on intermediate ordinary values. *)
let LH_ASKS = new_recursive_definition list_RECURSION
 `(!us q. lh_asks ([]:A list) (us:(A lh_note->bool)list) (q:A lh_note->bool) = q) /\
  (!x:A xs us q. lh_asks (CONS x xs) us q =
     lh_asks xs (TL us) (lh_ask q x (HD us)))`;;

let LH_INPUT_FLOW = new_definition
 `lh_input_flow (b:A list->(num->A lh_note->bool)->A lh_note->bool) <=>
    !xs p:(A lh_note->bool)->num->A lh_note->bool.
       (!i. lh_flow (\s. p s i)) ==> lh_flow (\s. b xs (p s))`;;

let LH_CURRY_ASK = prove
 (`!N:A->bool b xs p n x u.
    lh_input_flow b /\ lh_admissible N x u ==>
    lh_ask (lh_curry_notes N b xs p (SUC n)) x u =
    lh_curry_notes N b (CONS x xs) (lh_push u p) n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_INPUT_FLOW] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[LH_CURRY_NOTES] THEN
  MATCH_MP_TAC (BETA_RULE (ISPECL [`N:A->bool`;`(:A)`;
    `\a v. lh_curry_notes (N:A->bool) b (CONS a xs) (lh_push v p) n`;
    `x:A`;`u:A lh_note->bool`] LH_ASK_TABULATE)) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN MATCH_MP_TAC LH_CURRY_NOTES_FLOW THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN INDUCT_TAC THEN
  REWRITE_TAC[LH_PUSH; LH_FLOW_BASE]);;

let LH_STACK_CONS = prove
 (`!xs:A list u p. lh_row_values p (CONS u xs) = lh_row_values (lh_push u p) xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; LH_ROW_VALUES; LENGTH] THEN
  X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i < LENGTH (xs:A list)` THENL
   [ASM_SIMP_TAC[ARITH_RULE `i < n ==> i < SUC n`;
       ARITH_RULE `i < n ==> SUC n - SUC i = SUC(n - SUC i)`; EL; TL];
    ASM_CASES_TAC `i = LENGTH (xs:A list)` THENL
     [ASM_REWRITE_TAC[LT_REFL; LT; SUB_REFL; EL; HD; LH_PUSH];
      ASM_SIMP_TAC[ARITH_RULE `~(i < n) ==> ~(i = n) ==> ~(i < SUC n)`;
        ARITH_RULE `~(i < n) ==> ~(i = n) ==> i - n = SUC(i - SUC n)`; LH_PUSH]]]);;

let LH_CURRY_ASKS = prove
 (`!xs:A list us N b ys p. lh_input_flow b /\ ALL2 (lh_admissible N) xs us ==>
    lh_asks xs us (lh_curry_notes N b ys p (LENGTH xs)) =
    b (APPEND (REVERSE xs) ys) (lh_row_values p us)`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL2; LH_ASKS; HD; TL; LENGTH; REVERSE; APPEND; NOT_CONS_NIL;
    CONJUNCT1 LH_CURRY_NOTES;
    prove(`!p:num->A. lh_row_values p [] = p`,
      REWRITE_TAC[FUN_EQ_THM; LH_ROW_VALUES; LENGTH; LT; SUB_0])] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_CURRY_ASK; LH_STACK_CONS;
    GSYM APPEND_ASSOC; APPEND]);;
