(* The witness invp belongs to the proof, never to source admission or the
   public fold. It may retain the actual finite prefix and private laws.
   The handler is fixed before the invariant and before any judgment. *)
let LH_PRESERVES_HISTORY = new_definition
 `lh_preserves_history (k:num->A->bool) handler raw cap invp <=>
    invp [] [] (lh_initial k) /\
    !xs e w a.
      invp xs e w /\ lh_live k e w /\ lh_indexed e /\
      lh_step_check lh_catalog cap e a /\
      lh_raw_test k w raw (lh_contribution a) (FST a)
      ==> let v = lh_advance k raw handler e w a in
          invp (APPEND xs [a]) (lh_record_out e a) v /\
          (~lh_plain_record a ==> lh_extension_data k e w (lh_record_out e a) v)`;;

let LH_INVARIANT_RUN = prove
 (`!l k:num->A->bool handler raw cap invp xs e w.
    oc_sizes k /\ lh_preserves_history k handler raw cap invp /\ invp xs e w /\
    lh_live k e w /\ lh_indexed e /\ lh_program lh_catalog cap e l /\
    lh_ax k raw handler e w l
    ==> lh_remaining k raw handler e w l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROGRAM; LH_AX; LH_REMAINING] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
     `e:lh_item list`;`w:lh_symbol->A list->A`;`h:lh_tx#lh_item list#(lh_item list)list`] o
    CONJUNCT2 o REWRITE_RULE[LH_PRESERVES_HISTORY; LET_DEF; LET_END_DEF]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`e:lh_item list`;
    `w:lh_symbol->A list->A`;`h:lh_tx#lh_item list#(lh_item list)list`;`lh_catalog`;`cap:num`] LH_MIXED_STEP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`cap:num`;
    `invp:(lh_tx#lh_item list#(lh_item list)list)list->lh_item list->(lh_symbol->A list->A)->bool`;
    `APPEND xs [h:lh_tx#lh_item list#(lh_item list)list]`] THEN ASM_REWRITE_TAC[]);;
