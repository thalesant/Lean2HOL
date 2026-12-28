let LH_NUM_MASK = new_definition
 `lh_num_mask (k:num->A->bool) w e N <=>
   (!x. x IN lh_el k (lh_val w e lh_r_nat) ==> N x) /\
   (lh_present e lh_bool_roles ==> !x. x IN lh_el k (lh_val w e lh_r_bool) ==> N x)`;;

let LH_NUMERIC_WATCH = prove
 (`!k:num->A->bool w e m r cap N d g p x y t.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    lh_primitives_ready k w e m r cap /\ lh_num_mask k w e N /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_numeric e p g x y t
    ==> N (lh_eval k w r d x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_NUMERIC; LH_PRIMITIVES_READY; LH_NUM_MASK] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (fun th -> if is_exists(concl th) then
    X_CHOOSE_THEN `op:lh_role` (X_CHOOSE_THEN `a:lh_term` (X_CHOOSE_THEN `b:lh_term`
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) th else ASSUME_TAC th)) THEN
  SUBGOAL_THEN `lh_present e lh_nat_roles /\ lh_present e [op]` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PRESENT; ALL]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_imp(concl th) && lhand(concl th) = `lh_present e lh_nat_roles`
    then STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `lh_present e lh_nat_roles`)) else failwith "nat") THEN
  UNDISCH_TAC `lh_operations (k:num->A->bool) w e en bt` THEN REWRITE_TAC[LH_OPERATIONS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!z. lh_has p g z (lh_sym e lh_r_nat) ==>
     ?i:num. lh_eval (k:num->A->bool) w r d z = en i` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[LH_HAS] THEN DISCH_TAC THEN
    SUBGOAL_THEN `lh_holds (k:num->A->bool) w r g z z (lh_sym e lh_r_nat)` MP_TAC THENL
     [MATCH_MP_TAC LH_RELATIVE THEN MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`] THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LH_HOLDS; LH_SAT; LH_EVAL_SYM] THEN
    DISCH_THEN(MP_TAC o SPEC `d:num->A`) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `lh_numbers (k:num->A->bool) w e en` THEN
    REWRITE_TAC[LH_NUMBERS; LH_COORDS_BIJ; BIJ; SURJ; IN_UNIV] THEN MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun tm -> MP_TAC(SPEC tm th)) [`a:lh_term`;`b:lh_term`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN
  ASM_SIMP_TAC[LH_EVAL_BINARY] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`en:num->A`;
     `bt:bool->A`;`op:lh_role`] LH_RESULT_IN) THEN
  ASM_CASES_TAC `lh_compare op` THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let LH_STRING_NOTES = new_definition
 `lh_string_notes (k:num->A->bool) w e r N J G d h <=>
   !bs. G (lh_bytes bs) = lh_notes k w r N J G d h
        (lh_apply (lh_sym e lh_r_oflist) (lh_chars e (lh_scalars bs)))`;;

let LH_LITERAL_WATCH = prove
 (`!k:num->A->bool w e m r cap N J G d h x y t.
    oc_sizes k /\ lh_primitives_ready k w e m r cap /\ lh_num_mask k w e N /\
    (lh_present e lh_text_roles ==> lh_string_notes k w e r N J G d h) /\ lh_literal e x y t
    ==> N (lh_eval k w r d x) \/
        ?bs. x = lh_string bs /\ G (lh_bytes bs) = lh_notes k w r N J G d h y`,
  REWRITE_TAC[LH_PRIMITIVES_READY; LH_NUM_MASK; LH_LITERAL; GSYM LH_TEXT_ROLES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC; DISJ1_TAC;
    DISJ2_TAC THEN EXISTS_TAC `bs:num list` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `lh_scalars bs = ns` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC LH_DECODE_UNIQUE THEN ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[LH_STRING_NOTES]) THEN ASM_SIMP_TAC[]]] THEN
  FIRST_X_ASSUM(fun th -> if is_imp(concl th) && lhand(concl th) = `lh_present e lh_nat_roles`
    then STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `lh_present e lh_nat_roles`)) else failwith "nat") THEN
  ASM_REWRITE_TAC[LH_EVAL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `lh_operations (k:num->A->bool) w e en bt` THEN
  REWRITE_TAC[LH_OPERATIONS; LH_NUMBERS; LH_COORDS] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;
