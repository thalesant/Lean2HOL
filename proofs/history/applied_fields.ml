let LH_APPLIED_FIELDS = prove
 (`!k:num->A->bool v d cs rows owner result C l w.
    let old = lh_truth_rules k v d cs rows owner result in
    oc_sizes k /\ 0 < l /\ (!j. j IN cs ==> lh_layout k v l d (rows j)) /\
    lh_predicate_presentation k v d cs rows owner result (lh_generated old) C /\
    lh_applicable old w
    ==> lh_row_number k w IN cs /\ ?ys.
         C (lh_out old w) (lh_row_number k w) ys /\
         lh_match_given k (rows (lh_row_number k w)) (SND (lh_unpair k w)) ys /\
         lh_field_tuple k (rows (lh_row_number k w)) ys = SND (lh_unpair k w)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_APPLICABLE; GSYM LH_NEEDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `w IN lh_shape_set (k:num->A->bool) v d cs rows` ASSUME_TAC THENL
   [UNDISCH_TAC `lh_enabled (lh_truth_rules (k:num->A->bool) v d cs rows owner result) w` THEN REWRITE_TAC[LH_TRUTH_RULES; LH_ENABLED; IN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`l:num`;`d:num->A`;
    `cs:num->bool`;`rows:num->lh_slot list`;`w:A`] LH_SHAPE_LAYOUT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;
    `cs:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;
    `l:num`;`w:A`;`lh_generated (lh_truth_rules (k:num->A->bool) v d cs rows owner result)`]
    LH_TRUTH_PREMISES) THEN
  ASM_REWRITE_TAC[LH_FILLED; LH_SHAPE_TARGET] THEN STRIP_TAC THEN
  EXISTS_TAC `ys:A list` THEN
  FIRST_ASSUM(MP_TAC o SPEC `lh_row_number (k:num->A->bool) w` o
    GEN_REWRITE_RULE I [LH_PREDICATE_PRESENTATION]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`SND (lh_unpair (k:num->A->bool) w)`;
    `ys:A list`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[LH_TRUTH_RULES; LH_OUT; LH_SHAPE_INDEX; LET_DEF; LET_END_DEF] THEN ITAUT_TAC);;
