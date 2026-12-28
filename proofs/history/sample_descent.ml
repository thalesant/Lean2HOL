let LH_ROUTE_PRIOR = prove
 (`!k:num->A->bool w r e v z ds ts tag xs cs b is i slots shape d n l coords rows owner result witness.
    oc_sizes k /\ lh_agrees (lh_vocab e) w v /\
    ALL (lh_reads (lh_vocab e) r) ds /\ ALL (lh_reads (lh_vocab e) r) ts /\
    lh_input_route k (lh_eval k w r) z ds ts tag xs cs b is /\
    0 < l /\ lh_layout k (lh_eval k v r) l d slots /\ shape IN lh_choices k (lh_eval k v r) d slots /\
    lh_branch_at k d slots shape n z i ds ts /\
    slots = rows (lh_row_number k witness) /\ shape = SND (lh_unpair k witness)
    ==> ALL (lh_valid k) xs /\ lh_tuple k xs IN lh_samples k (lh_eval k v r) z ds /\
        b = tag /\ is = MAP (lh_eval k v r (lh_extend_tuple k z (lh_tuple k xs))) ts /\
        (i,is) IN lh_prior_inputs (lh_truth_rules k (lh_eval k v r) d coords rows owner result) witness`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_bounded (k:num->A->bool) (lh_eval k v r) l z ds` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_BRANCH_BOUND THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ds:lh_term list`;`k:num->A->bool`;`lh_eval (k:num->A->bool) v r`;
      `z:num->A`;`l:num`;`ts:lh_term list`;`tag:num`;`xs:A list`;`cs:A list`;
      `b:num`;`is:A list`] LH_ROUTE_SAMPLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `lh_input_route (k:num->A->bool) (lh_eval k w r) z ds ts tag =
                   lh_input_route k (lh_eval k v r) z ds ts tag`
      (fun th -> ASM_REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM] LH_ROUTE_AGREEMENT) THEN
    EXISTS_TAC `lh_vocab e` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] LH_PRIOR_BRANCH) THEN
  MAP_EVERY EXISTS_TAC [`n:num`;`ds:lh_term list`;`l:num`] THEN ASM_MESON_TAC[]);;

(* Preserve the same witness, field position, observed inputs and
   numerical indices. The route supplies the compact reads directly. *)
let LH_HISTORY_SAMPLE_DESCENT = prove
 (`!zs k:num->A->bool w exp m r cap q fs ps height ctx c u own js ss slots rs d ys endd
       shape n f N base notes J G P g W B tag count xs cs b is e v l coords rows owner result witness.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count /\
    lh_paint_frame k w r N ps base ctx d notes /\ lh_walk_fields k w r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps height ctx c u own js zs ss slots rs /\
    lh_match_given k slots shape ys /\ n < LENGTH zs /\ EL n zs = lh_assume f /\
    (?t. lh_painted P g (n + (LENGTH ctx - LENGTH ps)) f t /\
      lh_follow k (lh_notes k w r N J G (lh_before_field d ys n) (ITER n (lh_push {}) notes) t) xs cs b is) /\
    lh_known e r q /\ lh_agrees (lh_vocab e) w v /\
    0 < l /\ lh_layout k (lh_eval k v r) l (d o u) slots /\
    shape IN lh_choices k (lh_eval k v r) (d o u) slots /\
    slots = rows (lh_row_number k witness) /\ shape = SND (lh_unpair k witness)
    ==> ?i z ds ts. W i = B /\ i < LENGTH fs /\
          lh_branch_at k (d o u) slots shape n z i ds ts /\
          ALL (lh_valid k) xs /\ lh_tuple k xs IN lh_samples k (lh_eval k v r) z ds /\
          b = tag /\ is = MAP (lh_eval k v r (lh_extend_tuple k z (lh_tuple k xs))) ts /\
          (i,is) IN lh_prior_inputs (lh_truth_rules k (lh_eval k v r) (d o u) coords rows owner result) witness`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL LH_FIELD_ROUTE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    EXISTS_TAC `t:lh_term` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`i:num`;`z:num->A`;`ds:lh_term list`;`ts:lh_term list`] THEN
  REPEAT(FIRST_ASSUM (fun th -> CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC])) THEN
  MATCH_MP_TAC LH_ROUTE_PRIOR THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`e:lh_item list`;`cs:A list`;`slots:lh_slot list`;
    `shape:A`;`n:num`;`l:num`] THEN
  FIRST_ASSUM(CONJUNCTS_THEN ASSUME_TAC o C MATCH_MP (ASSUME `lh_known e r q`) o SPEC `e:lh_item list`) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_DESCENT_DATA]) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
