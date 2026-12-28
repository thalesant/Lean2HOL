let LH_EVAL_BINARY = prove
 (`!k:num->A->bool w r d e op a b.
      lh_eval k w r d (lh_binary e op a b) =
      lh_twice k (lh_val w e op) (lh_eval k w r d a) (lh_eval k w r d b)`,
  REWRITE_TAC[LH_BINARY; LH_APPS; LH_EVAL; LH_TWICE; LH_EVAL_SYM]);;

let LH_TYPED_NUMBER = prove
 (`!k:num->A->bool w e r d en p g q.
    lh_numbers k w e en /\ lh_premises k w r q p /\ lh_fits k w r g d
    ==> !x. lh_has p g x (lh_sym e lh_r_nat) ==> ?i. lh_eval k w r d x = en i`,
  REWRITE_TAC[LH_NUMBERS; LH_COORDS] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `lh_decode_num (en:num->A) (lh_eval k w r d x)` THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `lh_holds (k:num->A->bool) w r g x x (lh_sym e lh_r_nat)` MP_TAC THENL
   [ASM_MESON_TAC[LH_PREM_HAS]; REWRITE_TAC[LH_HOLDS; LH_SAT; LH_EVAL_SYM] THEN ASM_MESON_TAC[]]);;

let LH_PATTERN_READ = prove
 (`!k:num->A->bool w e r d en p g.
    lh_numbers k w e en /\
    (!x. lh_has p g x (lh_sym e lh_r_nat) ==> ?i. lh_eval k w r d x = en i)
    ==> (!x. lh_zero_pat e x ==> lh_eval k w r d x = en 0) /\
        (!x y. lh_suc_pat e p g x y ==>
               ?i. lh_eval k w r d x = en (SUC i) /\ lh_eval k w r d y = en i)`,
  REWRITE_TAC[LH_NUMBERS; LH_ZERO_PAT; LH_SUC_PAT] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_EVAL; LH_EVAL_SYM] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `y:lh_term`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `n:num` THEN REWRITE_TAC[]]);;

let LH_OPEN_VALUE = prove
 (`!k:num->A->bool w e r d en bt p g op a b y.
    lh_operations k w e en bt /\
    (!x. lh_has p g x (lh_sym e lh_r_nat) ==> ?i. lh_eval k w r d x = en i) /\
    lh_present e [op] /\ (lh_compare op ==> lh_present e lh_bool_roles) /\
    lh_has p g a (lh_sym e lh_r_nat) /\ lh_has p g b (lh_sym e lh_r_nat) /\
    lh_open_eq e p g op a b y
    ==> lh_eval k w r d (lh_binary e op a b) = lh_eval k w r d y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_OPERATIONS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`r:num->num`;
    `d:num->A`;`en:num->A`;`p:lh_goal->bool`;`g:lh_entry list`] LH_PATTERN_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zero") (LABEL_TAC "succ")) THEN
  UNDISCH_TAC `lh_numbers (k:num->A->bool) w e en` THEN REWRITE_TAC[LH_NUMBERS] THEN
  STRIP_TAC THEN
  REWRITE_TAC[LH_OPEN_EQ; LH_COMPARE] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM (fun th -> if is_eq (concl th) && lhs(concl th) = `op:lh_role` then SUBST_ALL_TAC th else failwith "op") THEN
  REPEAT(FIRST_X_ASSUM (fun th -> if is_comb(concl th) &&
    mem (fst(dest_const(fst(strip_comb(concl th))))) ["lh_suc_pat";"lh_zero_pat"]
    then USE_THEN (if fst(dest_const(fst(strip_comb(concl th)))) = "lh_suc_pat" then "succ" else "zero")
                  (fun rule -> STRIP_ASSUME_TAC(MATCH_MP rule th))
    else failwith "not a pattern")) THEN
  ASM_REWRITE_TAC[LH_EVAL_BINARY; LH_EVAL_SYM; LH_EVAL; LH_TRUTH] THEN
  (SUBGOAL_THEN `(?i:num. lh_eval (k:num->A->bool) w r d a = en i) /\
                (?j:num. lh_eval k w r d b = en j)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_COMPARE; LH_ROLE_DISTINCT]) THEN
  TRY (SUBGOAL_THEN `lh_booleans (k:num->A->bool) w e bt` MP_TAC THENL [ASM_SIMP_TAC[] THEN NO_TAC; REWRITE_TAC[LH_BOOLEANS] THEN STRIP_TAC]) THEN
  ASM_SIMP_TAC[LH_OPS; MEM; LH_RESULT; LH_NATIVE; LH_ROLE_DISTINCT; ADD_CLAUSES; SUB_0;
    MULT_CLAUSES; EXP; NOT_SUC; LE; LE_0; SUC_INJ; LE_SUC; MULT_SYM; ADD_SYM]);;

let LH_NUMERIC_VALUE = prove
 (`!k:num->A->bool w e r d en bt p g q x y t.
    lh_operations k w e en bt /\ lh_premises k w r q p /\ lh_fits k w r g d /\
    lh_numeric e p g x y t
    ==> lh_eval k w r d x = lh_eval k w r d y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_NUMERIC] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_OPEN_VALUE THEN
    MAP_EVERY EXISTS_TAC [`en:num->A`;`bt:bool->A`;`p:lh_goal->bool`;`g:lh_entry list`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LH_TYPED_NUMBER THEN EXISTS_TAC `q:lh_entry list->num->lh_term->lh_level->num->lh_term->bool` THEN
      ASM_MESON_TAC[LH_OPERATIONS]; ASM_MESON_TAC[LH_PRESENT; ALL]];
    SUBGOAL_THEN `lh_present e [k']` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_PRESENT; ALL]; ALL_TAC] THEN
    UNDISCH_TAC `lh_operations (k:num->A->bool) w e en bt` THEN REWRITE_TAC[LH_OPERATIONS] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[LH_EVAL_BINARY] THEN
    SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d a = en (i:num) /\ lh_eval k w r d b = en (j:num)`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC LH_DIGIT_VALUE THEN EXISTS_TAC `e:lh_item list` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC LH_CLOSED_RESULT THEN ASM_MESON_TAC[]]]);;
