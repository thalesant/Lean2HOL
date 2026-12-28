let LH_BOUNDED_SAMPLE_VALID = prove
 (`!k:num->A->bool v l u es y.
    oc_sizes k /\ lh_bounded k v l u es /\ y IN lh_samples k v u es
    ==> lh_valid k y`,
  MESON_TAC[LH_TYPED_SAMPLES; LH_TUPLE_VALID]);;

let LH_PRIOR_BRANCH = prove
 (`!k:num->A->bool v d cs rows owner result w n u i es ts l.
    oc_sizes k /\ lh_bounded k v l u es /\
    lh_branch_at k d (rows (lh_row_number k w)) (SND (lh_unpair k w)) n u i es ts
    ==> !y. y IN lh_samples k v u es ==>
        (i,MAP (v (lh_extend_tuple k u y)) ts) IN
        lh_prior_inputs (lh_truth_rules k v d cs rows owner result) w`,
  REWRITE_TAC[LH_PRIOR_INPUTS; LH_TRUTH_RULES; LH_POSITIONS; LH_INPUT_AT;
              LH_SHAPE_PORTS; LH_SHAPE_TARGET; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `lh_pair (k:num->A->bool) (lh_nat k (0 + n)) y` THEN
  MATCH_MP_TAC LH_SLOT_PORT THEN EXISTS_TAC `es:lh_term list` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_BOUNDED_SAMPLE_VALID]);;

let LH_TRUTH_POSITION = prove
 (`!k:num->A->bool v d cs rows owner result w l p.
    oc_sizes k /\ 0 < l /\ lh_layout k v l d (rows (lh_row_number k w)) /\
    SND (lh_unpair k w) IN lh_choices k v d (rows (lh_row_number k w)) /\
    p IN lh_positions (lh_truth_rules k v d cs rows owner result) w
    ==> ?n u i es ts y.
       lh_branch_at k d (rows (lh_row_number k w)) (SND (lh_unpair k w)) n u i es ts /\
       lh_bounded k v l u es /\ y IN lh_samples k v u es /\
       p = lh_pair k (lh_nat k n) y /\
       lh_input_at (lh_truth_rules k v d cs rows owner result) w p =
           (i,MAP (v (lh_extend_tuple k u y)) ts)`,
  REWRITE_TAC[LH_TRUTH_RULES; LH_POSITIONS; LH_INPUT_AT; LH_SHAPE_PORTS; LH_SHAPE_TARGET] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_PORT_SLOT) THEN
  MAP_EVERY EXISTS_TAC [`n:num`;`u:num->A`;`i:num`;`es:lh_term list`;`ts:lh_term list`;`y:A`] THEN
  SUBGOAL_THEN `lh_bounded (k:num->A->bool) v l u es` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_BRANCH_BOUND]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(rows:num->lh_slot list) (lh_row_number (k:num->A->bool) w)`;
    `k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;`SND (lh_unpair (k:num->A->bool) w)`;
    `n:num`;`u:num->A`;`i:num`;`es:lh_term list`;`ts:lh_term list`;`y:A`;`0`] LH_SLOT_PORT) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[LH_BOUNDED_SAMPLE_VALID]);;
