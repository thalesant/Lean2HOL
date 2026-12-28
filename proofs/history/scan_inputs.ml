(* The later parameter notes are empty. The old ones are observations
   of the actual arguments. Compare only the supported stack entries. *)
let LH_SCAN_INPUTS = new_definition
 `lh_scan_inputs (k:num->A->bool) v r N K H x y s l n d h u j <=>
    lh_shifted (x:num->A) n d /\ lh_shifted y n u /\ lh_shifted (\i. {}) n j /\
    (!i. i < n + l ==> d i = (lh_eval k v r u o ITER n lh_lift s) i /\
                         h i = (lh_notes k v r N K H u j o ITER n lh_lift s) i)`;;

let LH_SCAN_PUSH = prove
 (`!k:num->A->bool v r N K H x y s l n d h u j z a.
    lh_scan_inputs k v r N K H x y s l n d h u j ==>
    lh_scan_inputs k v r N K H x y s l (SUC n)
      (lh_push z d) (lh_push a h) (lh_push z u) (lh_push a j)`,
  REWRITE_TAC[LH_SCAN_INPUTS; ITER; LH_EVAL_LIFT; LH_NOTES_LIFT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[LH_SHIFTED_PUSH] THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[LH_PUSH; ADD_CLAUSES; LT_SUC]);;

let LH_SCAN_BASE = prove
 (`!k:num->A->bool v r N K H x y s l h.
    (!i. i < l ==> x i = lh_eval k v r y (s i) /\ h i = lh_notes k v r N K H y (\j. {}) (s i))
    ==> lh_scan_inputs k v r N K H x y s l 0 x h y (\i. {})`,
  REWRITE_TAC[LH_SCAN_INPUTS; LH_SHIFTED; ITER; ADD_CLAUSES; o_THM; FUN_EQ_THM] THEN MESON_TAC[]);;

let LH_SCAN_FIELDS = prove
 (`!m k:num->A->bool v r N K H x y s l n d h u j ys.
    lh_scan_inputs k v r N K H x y s l n d h u j
    ==> lh_scan_inputs k v r N K H x y s l (m+n) (lh_before_field d ys m)
          (ITER m (lh_push {}) h) (lh_before_field u ys m) (ITER m (lh_push {}) j)`,
  INDUCT_TAC THEN REWRITE_TAC[LH_BEFORE_FIELD; ADD_CLAUSES] THENL
   [REWRITE_TAC[ITER];
    REWRITE_TAC[ITER_ALT] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[ARITH_RULE `SUC (m+n) = m + SUC n`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[LH_SCAN_PUSH]]);;

let LH_RAW_COMPARE = prove
 (`!k:num->A->bool w r0 J G v r N K H x y s rho p n d h u j e old q hits m keys t.
    lh_scan_domain e old p q hits m keys r0 n t /\
    lh_scan_inputs k v r N K H x y s (SND p) n d h u j /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    lh_agrees keys w v /\ (!z. z IN keys ==> G z = H z) /\
    (!f i. lh_projection f i IN keys ==> J f = K f)
    ==> lh_eval k w r0 d t = lh_eval k v r u (lh_special_term s rho n t) /\
        lh_notes k w r0 N J G d h t = lh_notes k v r N K H u j (lh_special_term s rho n t)`,
  REWRITE_TAC[LH_SPECIAL_TERM; LH_EVAL_SUB; LH_EVAL_INST; LH_NOTES_SUB; LH_NOTES_INST;
    LH_SCAN_DOMAIN; LH_SCAN_INPUTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_NOTES_SUPPORT_AT THEN
  MAP_EVERY EXISTS_TAC [`keys:lh_symbol->bool`;`m:num`;`n + SND (p:lh_level list#num)`] THEN
  ASM_REWRITE_TAC[]);;
