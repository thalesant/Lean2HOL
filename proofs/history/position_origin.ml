let LH_POSITION_ORIGIN = prove
 (`!k:num->A->bool v0 d0 cs0 rows0 owner0 result0 w0 names s W c prefix
     v d cs rows owner result w l.
    oc_sizes k /\ 0 < l /\ lh_layout k v l d (rows (lh_row_number k w)) /\
    SND (lh_unpair k w) IN lh_choices k v d (rows (lh_row_number k w)) /\
    (!n u i es ts y.
        lh_branch_at k d (rows (lh_row_number k w)) (SND (lh_unpair k w)) n u i es ts /\
        c i /\ y IN lh_samples k v u es
        ==> lh_child_origin names s W
             (lh_prior_inputs (lh_truth_rules k v0 d0 cs0 rows0 owner0 result0) w0)
             (prefix i) (MAP (v (lh_extend_tuple k u y)) ts))
    ==> let sys = lh_truth_rules k v d cs rows owner result in
        let old = lh_truth_rules k v0 d0 cs0 rows0 owner0 result0 in
        !p. p IN lh_positions sys w /\ c (FST (lh_input_at sys w p))
            ==> lh_child_origin names s W (lh_prior_inputs old w0)
                (prefix (FST (lh_input_at sys w p))) (SND (lh_input_at sys w p))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;
    `cs:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;
    `w:A`;`l:num`;`p:A`] LH_TRUTH_POSITION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(c:num->bool) (FST (lh_input_at
    (lh_truth_rules (k:num->A->bool) v d cs rows owner result) w p))` THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`;`u:num->A`;`i:num`;
    `es:lh_term list`;`ts:lh_term list`;`y:A`]) THEN ASM_REWRITE_TAC[]);;
