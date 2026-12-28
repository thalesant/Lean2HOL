(* The fallback cannot add a true proposition off the legal domain.
   Every generated truth has an enabled last rule. *)
let LH_TRUTH_DOMAIN = prove
 (`!k:num->A->bool ev d cs rows owner result D.
    (!s. s IN lh_shape_set k ev d cs rows ==>
         D (lh_shape_index k ev d owner result s))
    ==> !z. lh_star k IN lh_el k (lh_pred_header k ev d cs rows owner result z) /\
            oc_sizes k ==> D z`,
  REWRITE_TAC[LH_PRED_HEADER; GSYM LH_TRUTH_GENERATED] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `z IN lh_generated
       (lh_truth_rules (k:num->A->bool) ev d cs rows owner result)` MP_TAC THENL
   [FIRST_ASSUM(fun sz -> let law = CONJUNCT1(CONJUNCT2(MATCH_MP LH_PRP_LAWS sz)) in
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [law])); ALL_TAC] THEN
  ONCE_REWRITE_TAC[LH_GENERATED_CASES] THEN
  REWRITE_TAC[LH_APPLICABLE; LH_TRUTH_RULES; LH_ENABLED; LH_OUT] THEN ASM_MESON_TAC[IN]);;

let LH_LOADED_TRUTHS = prove
 (`!k:num->A->bool w v e m r cap wide ps h d xs fallback pub c.
    let D = lh_index_domain k w r d wide in
    let code = lh_loaded_code k v r m wide xs d fallback in
    lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_check_families e m r cap wide ps h /\
    (!z. lh_star k IN lh_el k (fallback z) ==> D z) /\
    (!z. D z ==> code z = pub z)
    ==> lh_copy_truths k c code =
          {z | D z /\ c (FST z) /\ lh_star k IN lh_el k (pub z)}`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_COPY_TRUTHS; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `z:num#A list` THEN
  ASM_CASES_TAC `lh_index_domain (k:num->A->bool) w r d wide z` THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~lh_index_domain (k:num->A->bool) v r d wide z` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_INDEX_RETURN]; ASM_REWRITE_TAC[LH_LOADED_CODE] THEN ASM_MESON_TAC[]]);;
