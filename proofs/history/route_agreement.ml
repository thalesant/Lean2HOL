(* The rule uses the predecessor table on compact expressions. The
   exposed written field uses the temporary extended table. *)
let LH_ROUTE_AGREEMENT = prove
 (`!ds ts s r k:num->A->bool w v.
    lh_agrees s w v /\ ALL (lh_reads s r) ds /\ ALL (lh_reads s r) ts
    ==> !d b. lh_input_route k (lh_eval k w r) d ds ts b =
              lh_input_route k (lh_eval k v r) d ds ts b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; LH_INPUT_ROUTE] THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `MAP (lh_eval (k:num->A->bool) w r d) ts = MAP (lh_eval k v r d) ts`
      SUBST1_TAC THENL
     [MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
      ASM_MESON_TAC[LH_EVAL_AGREE; ALL_MEM]; REFL_TAC]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ts:lh_term list`;`s:lh_symbol->bool`;`r:num->num`;
    `k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d h = lh_eval k v r d h` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_EVAL_AGREE]; ASM_REWRITE_TAC[]]);;
