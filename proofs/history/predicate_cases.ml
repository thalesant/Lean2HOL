(* A completed predicate presentation gives introduction and cases on
   written lists. The old ordinary choice is retained for path replay. *)
let LH_PRESENTED_CASES = prove
 (`!k:num->A->bool v d cs rows owner result C l.
    let sys = lh_truth_rules k v d cs rows owner result in
    oc_sizes k /\ 0 < l /\ (!j. j IN cs ==> lh_layout k v l d (rows j)) /\
    lh_predicate_presentation k v d cs rows owner result (lh_generated sys) C
    ==> !q. q IN lh_generated sys <=> ?j ys. j IN cs /\ C q j ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `q:num#A list` THEN EQ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [LH_GENERATED_CASES] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;
      `cs:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;
      `C:num#A list->num->A list->bool`;`l:num`;`w:A`] LH_APPLIED_FIELDS) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;
    `cs:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;
    `lh_generated (lh_truth_rules (k:num->A->bool) v d cs rows owner result)`;
    `C:num#A list->num->A list->bool`;`l:num`;`j:num`;`q:num#A list`;`ys:A list`]
    LH_FIELDS_APPLY) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_NEEDS] THEN
  GEN_REWRITE_TAC RAND_CONV [LH_GENERATED_CASES] THEN REWRITE_TAC[LH_APPLICABLE] THEN MESON_TAC[]);;
