(* The previous induction may supply actual fields, including a field
   which only became recursive on specialization. Repack that very
   tuple at the public valuation to discharge all child premises. *)
let LH_REPLAY_FILLED = prove
 (`!k:num->A->bool v d cs rows owner result h c X P prefix names s W old.
    oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
    (!w b. lh_applicable old w /\ c b /\ prefix b = lh_sub s (W (FST (lh_out old w))) ==>
      ?u. u IN lh_shape_set k v d cs rows /\
          lh_shape_index k v d owner result u = (b,SND (lh_out old w)) /\
          lh_filled k v d rows u (lh_mix c X P) /\
          (!p. p IN lh_shape_ports k v d rows u /\ c (FST (lh_shape_target k v d rows u p)) ==>
             lh_child_trace k names s W (lh_prior_inputs old w)
               (prefix (FST (lh_shape_target k v d rows u p))) (SND (lh_shape_target k v d rows u p))))
    ==> lh_replay_rules k (lh_truth_rules k v d cs rows owner result) c X P prefix names s W old`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_REPLAY_RULES] THEN
  MAP_EVERY X_GEN_TAC [`w:A`;`b:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`w:A`;`b:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN EXISTS_TAC `u:A` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;
    `cs:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;
    `h:num`;`u:A`;`lh_mix c X P:num#A list->bool`] LH_TRUTH_PREMISES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[LH_TRUTH_RULES; LH_ENABLED; LH_OUT; LH_POSITIONS; LH_INPUT_AT] THEN
  ASM_MESON_TAC[IN]);;

let LH_PREDICATE_HEADERS = prove
 (`!k:num->A->bool v d cs rows owner result h c P H.
    let sys = lh_truth_rules k v d cs rows owner result in
    oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
    (!X s. s IN lh_shape_set k v d cs rows /\ c (FST (lh_shape_index k v d owner result s)) /\
           lh_filled k v d rows s (lh_mix c X (P X))
           ==> lh_shape_index k v d owner result s IN P X) /\
    (!X. lh_copy_data k sys c X (P X)) /\
    (!X. H X = lh_pred_f sys c X (P X))
    ==> (!X. P X = lh_lfp (lh_pred_g sys c X)) /\
        (!q. lh_pred_header k v d cs rows owner result q =
          lh_prp k (if c (FST q) then q IN P (lh_lfp H) else q IN lh_lfp H)) /\
        (!R. (!w. lh_enabled sys w /\ lh_needs sys w (lh_mix c (lh_lfp H) (P (lh_lfp H))) /\
                  (!p. p IN lh_positions sys w ==> R (lh_input_at sys w p))
                    ==> R (lh_out sys w))
             ==> !q. q IN lh_mix c (lh_lfp H) (P (lh_lfp H)) ==> R q)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;
    `lh_truth_rules (k:num->A->bool) v d cs rows owner result`;`c:num->bool`;
    `P:(num#A list->bool)->num#A list->bool`;`H:(num#A list->bool)->num#A list->bool`]
    LH_RESTORE_PREDICATES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN MATCH_MP_TAC LH_PUBLIC_INTROS THEN
    EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[LH_PRED_HEADER; GSYM LH_TRUTH_GENERATED; LH_MIX_AT];
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_RESTORED_INDUCTION THEN
      EXISTS_TAC `lh_truth_rules (k:num->A->bool) v d cs rows owner result` THEN
      ASM_REWRITE_TAC[]]]);;
