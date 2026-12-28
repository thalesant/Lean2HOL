(* The last conjunct required by lh_replay_rules. Only occupied copied
   branches need matching. In particular, an empty dependent product
   creates no request for an earlier child. *)
let LH_PREDICATE_PATHS = prove
 (`!k:num->A->bool v0 d0 cs0 rows0 owner0 result0 w0 names s W c prefix
     v d cs rows owner result w l.
    oc_sizes k /\ 0 < l /\ lh_layout k v l d (rows (lh_row_number k w)) /\
    SND (lh_unpair k w) IN lh_choices k v d (rows (lh_row_number k w)) /\
    (!n u i es ts.
        lh_branch_at k d (rows (lh_row_number k w)) (SND (lh_unpair k w)) n u i es ts /\
        c i /\ ~(lh_samples k v u es = {})
        ==> lh_route_match k v0 d0 rows0 w0 names s W (prefix i) v u es ts)
    ==> let sys = lh_truth_rules k v d cs rows owner result in
        let old = lh_truth_rules k v0 d0 cs0 rows0 owner0 result0 in
        !p. p IN lh_positions sys w /\ c (FST (lh_input_at sys w p))
            ==> lh_child_trace k names s W (lh_prior_inputs old w0)
                (prefix (FST (lh_input_at sys w p))) (SND (lh_input_at sys w p))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;
    `cs:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;
    `w:A`;`l:num`;`p:A`] LH_TRUTH_POSITION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(c:num->bool) (FST (lh_input_at
    (lh_truth_rules (k:num->A->bool) v d cs rows owner result) w p))` THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_MATCHED_INPUT THEN MAP_EVERY EXISTS_TAC [`es:lh_term list`;`l:num`] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NOT_IN_EMPTY]);;
