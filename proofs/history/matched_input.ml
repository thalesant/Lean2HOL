let LH_MATCHED_INPUT = prove
 (`!k:num->A->bool v0 d0 cs0 rows0 owner0 result0 w0 names s W z v u ds ts l' y.
    oc_sizes k /\ lh_bounded k v l' u ds /\ y IN lh_samples k v u ds /\
    lh_route_match k v0 d0 rows0 w0 names s W z v u ds ts
    ==> lh_child_trace k names s W
         (lh_prior_inputs (lh_truth_rules k v0 d0 cs0 rows0 owner0 result0) w0)
         z (MAP (v (lh_extend_tuple k u y)) ts)`,
  REWRITE_TAC[LH_ROUTE_MATCH] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[LH_CHILD_TRACE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ds:lh_term list`;`k:num->A->bool`;`v:(num->A)->lh_term->A`;
    `u:num->A`;`l':num`;`ts:lh_term list`;`j:num`;`y:A`] LH_SAMPLE_ROUTE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_MARKED_CHILD THEN
  MAP_EVERY EXISTS_TAC [`a0:lh_symbol->A list->A`;`r0:num->num`;`N0:A->bool`;`J0:num->num`;
    `G0:lh_symbol->A lh_note->bool`;`e0:num->A`;`h0:num->A lh_note->bool`;
    `a:lh_symbol->A list->A`;`r:num->num`;`N:A->bool`;`J:num->num`;
    `G:lh_symbol->A lh_note->bool`;`e:num->A`;`h:num->A lh_note->bool`;
    `t:lh_term`;`earlier:lh_term`;`later:lh_term`;`paint0:lh_term->lh_term`;
    `paint:lh_term->lh_term`;`i:num`;`v0:(num->A)->lh_term->A`;`x:num->A`;
    `es:lh_term list`;`rs:lh_term list`;`b:num`;`n:num`;`l:num`;
    `lh_input_route (k:num->A->bool) v u ds ts j`;`m:num`;`xs:A list`;`cs:A list`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_PRIOR_BRANCH THEN
  MAP_EVERY EXISTS_TAC [`p:num`;`l:num`] THEN ASM_REWRITE_TAC[]);;
