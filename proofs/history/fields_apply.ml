let LH_FIELDS_APPLY = prove
 (`!k:num->A->bool v d cs rows owner result Z C l j q ys.
    oc_sizes k /\ 0 < l /\ (!a. a IN cs ==> lh_layout k v l d (rows a)) /\
    lh_predicate_presentation k v d cs rows owner result Z C /\ j IN cs /\ C q j ys
    ==> let x = lh_field_tuple k (rows j) ys in
        let w = lh_pair k (lh_nat k j) x in
        let sys = lh_truth_rules k v d cs rows owner result in
        lh_row_number k w = j /\ SND (lh_unpair k w) = x /\
        x IN lh_choices k v d (rows j) /\ lh_enabled sys w /\
        lh_out sys w = q /\ lh_needs sys w Z`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `j:num` o GEN_REWRITE_RULE I [LH_PREDICATE_PRESENTATION]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPECL [`q:num#A list`;`ys:A list`]) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `x = lh_field_tuple (k:num->A->bool) ((rows:num->lh_slot list) j) ys` THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) x` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(rows:num->lh_slot list) j`;`k:num->A->bool`;`v:(num->A)->lh_term->A`;
      `d:num->A`;`l:num`;`x:A`] LH_TYPED_CHOICES) THEN ASM_SIMP_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[LH_TUPLE_VALID]; ALL_TAC] THEN
  ABBREV_TAC `w = lh_pair (k:num->A->bool) (lh_nat k j) x` THEN
  SUBGOAL_THEN `lh_row_number (k:num->A->bool) w = j /\ SND (lh_unpair k w) = x`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "w" THEN ASM_SIMP_TAC[LH_NUMBERED_PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN `w IN lh_shape_set (k:num->A->bool) v d cs rows` ASSUME_TAC THENL
   [REWRITE_TAC[LH_SHAPE_SET; IN_ELIM_THM] THEN MAP_EVERY EXISTS_TAC [`j:num`;`x:A`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;
    `cs:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;
    `l:num`;`w:A`;`Z:num#A list->bool`] LH_TRUTH_PREMISES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [IN]) THEN
  ASM_REWRITE_TAC[LH_TRUTH_RULES; LH_ENABLED; LH_OUT; LH_SHAPE_INDEX; LET_DEF; LET_END_DEF;
    LH_FILLED; LH_SHAPE_TARGET] THEN
  EXISTS_TAC `ys:A list` THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `(C:num#A list->num->A list->bool) q j ys` THEN ASM_REWRITE_TAC[]);;
