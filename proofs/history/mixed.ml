(* Quantify only over real prefixes reached by this fold. No semantic
   conditions on an ordinary record. In particular no handler is
   consulted when interpreting postulates, definitions or theorems. *)
let LH_REMAINING = new_recursive_definition list_RECURSION
 `(!k:num->A->bool raw handler e w. lh_remaining k raw handler e w [] <=> T) /\
  (!k:num->A->bool raw handler e w a l.
   lh_remaining k raw handler e w (CONS a l) <=>
    (~lh_plain_record a /\ lh_live k e w ==> lh_extension_data k e w (lh_record_out e a)
      (lh_advance k raw handler e w a)) /\
    lh_remaining k raw handler (lh_record_out e a) (lh_advance k raw handler e w a) l)`;;

let LH_REMAINING_APPEND = prove
 (`!xs ys k:num->A->bool raw handler e w.
    lh_remaining k raw handler e w (APPEND xs ys) <=>
      lh_remaining k raw handler e w xs /\
      lh_remaining k raw handler (lh_record_run e xs) (lh_build k raw handler e w xs) ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; LH_RECORD_RUN; LH_BUILD; LH_REMAINING; CONJ_ASSOC]);;

let LH_MIXED_STEP = prove
 (`!k:num->A->bool raw handler e w a catalog cap.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_step_check catalog cap e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\
    (~lh_plain_record a /\ lh_live k e w ==>
      lh_extension_data k e w (lh_record_out e a) (lh_advance k raw handler e w a))
    ==> lh_agrees (lh_vocab e) w (lh_advance k raw handler e w a) /\
        lh_live k (lh_record_out e a) (lh_advance k raw handler e w a) /\
        lh_indexed (lh_record_out e a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_prepared (lh_record_out e a) /\ lh_indexed (lh_record_out e a)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_LIVE; LH_RECORD_STEP; LH_TX_CHAIN]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `lh_plain_record a` THENL
   [ASM_MESON_TAC[LH_PLAIN_MIXED];
    CONJ_TAC THENL [ASM_MESON_TAC[LH_EXTENSION_DATA]; ASM_MESON_TAC[LH_EXTENSION_LIVE]]]);;

let LH_MIXED_RUN = prove
 (`!l k:num->A->bool raw handler catalog cap e w.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_program catalog cap e l /\ lh_ax k raw handler e w l /\ lh_remaining k raw handler e w l
    ==> lh_live k (lh_record_run e l) (lh_build k raw handler e w l) /\
        lh_indexed (lh_record_run e l) /\ lh_agrees (lh_vocab e) w (lh_build k raw handler e w l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROGRAM; LH_AX; LH_REMAINING; LH_RECORD_RUN; LH_BUILD;
    LH_AGREES_REFL] THENL [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`e:lh_item list`;`w:lh_symbol->A list->A`;
    `h:lh_tx#lh_item list#(lh_item list)list`;`catalog:lh_item list->lh_role->num->lh_term->bool`;`cap:num`] LH_MIXED_STEP) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`catalog:lh_item list->lh_role->num->lh_term->bool`;`cap:num`;
    `lh_record_out e h`;`lh_advance (k:num->A->bool) raw handler e w h`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_AGREES_SMALLER; LH_AGREES_TRANS]);;
