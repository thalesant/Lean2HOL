(* The installed originals already range over all parameter tuples.
   Freeze their actual values at this tuple in the joint least pair. *)
let LH_FROZEN_TRUTH = prove
 (`!k:num->A->bool sys c P.
    let X = lh_generated sys DIFF lh_copy_mask c in
    oc_sizes k /\ lh_public_closed sys c X P /\ lh_copy_data k sys c X P
    ==> lh_generated sys INTER lh_copy_mask c = P /\
        lh_generated sys = lh_mix c X P /\
        (!R. (!w. lh_enabled sys w /\ lh_needs sys w (lh_mix c X P) /\
                 (!p. p IN lh_positions sys w ==> R (lh_input_at sys w p))
                 ==> R (lh_out sys w))
             ==> !q. q IN lh_mix c X P ==> R q)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_generated (sys:(num,A,A list,A)lh_system) INTER lh_copy_mask c = P`
    ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `lh_lfp (lh_pred_g (sys:(num,A,A list,A)lh_system) c
                            (lh_generated sys DIFF lh_copy_mask c))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LH_FREEZE_RIGHT THEN EXISTS_TAC `lh_pred_f (sys:(num,A,A list,A)lh_system) c` THEN
      REWRITE_TAC[LH_PRED_JOINT; LH_PRED_LEAST];
      ASM_MESON_TAC[LH_PREDICATE_COMPARISON]]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_generated (sys:(num,A,A list,A)lh_system) =
           lh_mix c (lh_generated sys DIFF lh_copy_mask c) P` ASSUME_TAC THENL
   [REWRITE_TAC[LH_MIX] THEN ASM SET_TAC[];
    REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_RESTORED_INDUCTION THEN
      EXISTS_TAC `sys:(num,A,A list,A)lh_system` THEN ASM_MESON_TAC[]]]);;

let LH_COPY_TRUTHS = new_definition
 `lh_copy_truths (k:num->A->bool) c (code:num#A list->A) =
    {q | c (FST q) /\ lh_star k IN lh_el k (code q)}`;;

let LH_MIX_CODES = prove
 (`!k:num->A->bool sys c code.
    let X = lh_generated (sys:(num,A,A list,A)lh_system) DIFF lh_copy_mask c in
    let P = lh_copy_truths k c code in
    oc_sizes k /\ (!q. code q IN lh_class k 0) /\
    (!q. ~c (FST q) ==> code q = lh_prp k (q IN lh_generated sys))
    ==> !q. lh_prp k (q IN lh_mix c X P) = code q`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_MIX_AT; LH_COPY_TRUTHS; IN_DIFF; LH_COPY_MASK;
              IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC LH_PROP_CODE THEN ASM_REWRITE_TAC[]);;
