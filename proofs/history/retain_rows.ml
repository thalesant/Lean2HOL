(* Both directions are needed. A decoded node gives its row by
   unpacking. A written case gives a shape by ordinary-field pairing. *)
let LH_RETAIN_ROWS = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag D c prior.
    let sys = lh_direct_rules k h v d b tab cs rows owner result tag in
    lh_direct_ready k h v d b tab cs rows /\
    lh_targets k v d cs rows owner result D /\
    (!q. c q IN lh_class k h /\ lh_el k (c q) = lh_fiber sys q) /\
    (!j. j IN cs ==>
       (!q ys. prior q j ys ==>
           lh_field_tuple k (rows j) ys IN lh_choices k v d (rows j) /\
           lh_match_given k (rows j) (lh_field_tuple k (rows j) ys) ys /\
           q = lh_index_at v (lh_extend_tuple k d (lh_field_tuple k (rows j) ys))
                 (owner j) (result j)) /\
       (!x ys. x IN lh_choices k v d (rows j) ==>
          (lh_actual_fields k v d (rows j) 0 x (c o lh_port_target k v d (rows j) 0 x) ys <=>
           lh_match_given k (rows j) x ys /\
           prior (lh_index_at v (lh_extend_tuple k d x) (owner j) (result j)) j ys)))
    ==> !q z. D q ==> (z IN lh_el k (c q) <=>
        ?j ys. j IN cs /\ prior q j ys /\
           z = lh_node k (lh_tuple k
                 [b (FST q);lh_sequence k h v d b tab q;lh_nat k (tag j)]) ys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`h:num`;`v:(num->A)->lh_term->A`;`d:num->A`;
    `b:num->A`;`tab:num->(lh_slot list)list`;`cs:num->bool`;`rows:num->lh_slot list`;
    `owner:num->num`;`result:num->lh_term list`;`tag:num->num`;`D:num#A list->bool`;
    `c:num#A list->A`] LH_DIRECT_DECODED_CASES) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LH_FROM_ROWS; LH_ROW_FIELDS; LH_SHAPE_TARGET; LH_SHAPE_INDEX; LET_DEF; LET_END_DEF] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `ys:A list` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`lh_row_number (k:num->A->bool) s`;`ys:A list`] THEN
    SUBGOAL_THEN `lh_row_number (k:num->A->bool) s IN cs /\
      SND (lh_unpair k s) IN lh_choices k v d (rows (lh_row_number k s))`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_DIRECT_READY; LH_SHAPE_LAYOUT]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `ys:A list` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`lh_pair (k:num->A->bool) (lh_nat k j) (lh_field_tuple k (rows j) ys)`;
      `ys:A list`] THEN
    SUBGOAL_THEN `lh_field_tuple k (rows (j:num)) ys IN lh_choices (k:num->A->bool) v d (rows j) /\
      lh_match_given k (rows j) (lh_field_tuple k (rows j) ys) ys /\
      q = lh_index_at v (lh_extend_tuple k d (lh_field_tuple k (rows j) ys)) (owner j) (result j)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `oc_sizes (k:num->A->bool) /\ lh_valid k (lh_field_tuple k (rows (j:num)) ys)`
      STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_DIRECT_READY; LH_CHOICES_SMALL; LH_SMALL_IN; LH_STAGE_VALID]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LH_SHAPE_SET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[LH_NUMBERED_PAIR] THEN ASM_MESON_TAC[]]]);;
