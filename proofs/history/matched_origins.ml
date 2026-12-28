(* The supplied row comparison only has to work for actual written
   fields. It may change the row number and the split between ordinary
   and recursive fields. *)
let LH_MATCHED_ORIGINS = prove
 (`!k:num->A->bool v0 d0 cs0 rows0 owner0 result0 C0 l0 v d cs rows owner result C l
     c X P prefix names s W.
    let old = lh_truth_rules k v0 d0 cs0 rows0 owner0 result0 in
    let sys = lh_truth_rules k v d cs rows owner result in
    oc_sizes k /\ 0 < l0 /\ (!j. j IN cs0 ==> lh_layout k v0 l0 d0 (rows0 j)) /\
    lh_predicate_presentation k v0 d0 cs0 rows0 owner0 result0 (lh_generated old) C0 /\
    0 < l /\ (!j. j IN cs ==> lh_layout k v l d (rows j)) /\
    lh_predicate_presentation k v d cs rows owner result (lh_mix c X P) C /\
    (!w b ys.
       lh_applicable old w /\ c b /\ prefix b = lh_sub s (W (FST (lh_out old w))) /\
       lh_row_number k w IN cs0 /\ C0 (lh_out old w) (lh_row_number k w) ys /\
       lh_match_given k (rows0 (lh_row_number k w)) (SND (lh_unpair k w)) ys /\
       lh_field_tuple k (rows0 (lh_row_number k w)) ys = SND (lh_unpair k w)
       ==> ?j. j IN cs /\ C (b,SND (lh_out old w)) j ys /\
          (!n u i es ts y.
             lh_branch_at k d (rows j) (lh_field_tuple k (rows j) ys) n u i es ts /\
             c i /\ y IN lh_samples k v u es
             ==> lh_child_origin names s W (lh_prior_inputs old w)
                   (prefix i) (MAP (v (lh_extend_tuple k u y)) ts)))
    ==> lh_replay_origins sys c X P prefix names s W old`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_REPLAY_ORIGINS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`w:A`;`b:num`] THEN STRIP_TAC THEN
  let old = [`k:num->A->bool`;`v0:(num->A)->lh_term->A`;`d0:num->A`;`cs0:num->bool`;
    `rows0:num->lh_slot list`;`owner0:num->num`;`result0:num->lh_term list`] in
  let fresh = [`v:(num->A)->lh_term->A`;`d:num->A`;`cs:num->bool`;`rows:num->lh_slot list`;
    `owner:num->num`;`result:num->lh_term list`] in
  MP_TAC(ISPECL (old @ [`C0:num#A list->num->A list->bool`;`l0:num`;`w:A`])
     LH_APPLIED_FIELDS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`w:A`;`b:num`;`ys:A list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `q = (b:num,SND (lh_out (lh_truth_rules (k:num->A->bool) v0 d0 cs0
                          rows0 owner0 result0) w))` THEN
  MP_TAC(ISPECL ([`k:num->A->bool`] @ fresh @
    [`lh_mix c X (P:num#A list->bool)`;`C:num#A list->num->A list->bool`;`l:num`;
     `j:num`;`q:num#A list`;`ys:A list`]) LH_FIELDS_APPLY) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `w' = lh_pair (k:num->A->bool) (lh_nat k j)
                     (lh_field_tuple k ((rows:num->lh_slot list) j) ys)` THEN
  EXISTS_TAC `w':A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL (old @ [`w:A`;`names:num list`;`s:num->lh_term`;`W:num->lh_term`;
    `c:num->bool`;`prefix:num->lh_term`] @ fresh @ [`w':A`;`l:num`]) LH_POSITION_ORIGIN) THEN
  ASM_SIMP_TAC[LET_DEF; LET_END_DEF]);;
