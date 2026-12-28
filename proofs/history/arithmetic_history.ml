let LH_ACCEPTED_RUN = prove
 (`!l k:num->A->bool raw handler limit ok xs.
    let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
    lh_arithmetic_prefix k raw handler limit xs /\ lh_program lh_catalog limit e l /\
    lh_ax k raw handler e w l /\ ALL ok l /\
    (!ys t. let old = lh_record_run [] ys and v = lh_prefix_table k raw handler ys in
      lh_arithmetic_prefix k raw handler limit ys /\ lh_step_check lh_catalog limit old t /\
      lh_raw_test k v raw (lh_contribution t) (FST t) /\ ok t
      ==> lh_arithmetic_prefix k raw handler limit (APPEND ys [t]))
    ==> lh_arithmetic_prefix k raw handler limit (APPEND xs l)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL;LH_PROGRAM;LH_AX;APPEND_NIL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN FIRST_ASSUM(MP_TAC o
    SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;`h:lh_tx#lh_item list#(lh_item list)list`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`;
    `limit:num`;`ok:(lh_tx#lh_item list#(lh_item list)list)->bool`;
    `APPEND xs [h:lh_tx#lh_item list#(lh_item list)list]`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_PREFIX_TABLE]) THEN
  ASM_REWRITE_TAC[LH_PREFIX_TABLE;LH_FOLD_APPEND;LH_PROGRAM_APPEND;LH_BUILD;LH_RECORD_RUN;
    GSYM APPEND_ASSOC; APPEND]);;

let LH_ACCEPTED_RESULT = prove
 (`!k:num->A->bool raw next limit ok l.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ax k raw handler [] (lh_initial k) l /\
    ALL ok l /\
    (!ys t. let old = lh_record_run [] ys and v = lh_prefix_table k raw handler ys in
      lh_arithmetic_prefix k raw handler limit ys /\ lh_step_check lh_catalog limit old t /\
      lh_raw_test k v raw (lh_contribution t) (FST t) /\ ok t
      ==> lh_arithmetic_prefix k raw handler limit (APPEND ys [t]))
    ==> lh_arithmetic_prefix k raw handler limit l /\ lh_live k e w /\
        lh_predicate_complete k w e /\
        (!m r cap g x y t. lh_derives e m r cap (lh_eq g x y t) ==> lh_holds k w r g x y t) /\
        (!xs ys. l = APPEND xs ys ==>
          lh_arithmetic_prefix k raw handler limit xs /\
          lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs) w)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!us. lh_program lh_catalog limit [] us /\
      lh_ax (k:num->A->bool) raw (lh_block_handler k next) [] (lh_initial k) us /\ ALL ok us ==>
      lh_arithmetic_prefix k raw (lh_block_handler k next) limit us` ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`us:(lh_tx#lh_item list#(lh_item list)list)list`;`k:num->A->bool`;`raw:lh_symbol->A`;
      `lh_block_handler (k:num->A->bool) next`;`limit:num`;`ok:(lh_tx#lh_item list#(lh_item list)list)->bool`;
      `[]:(lh_tx#lh_item list#(lh_item list)list)list`] LH_ACCEPTED_RUN) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF; LH_RECORD_RUN;APPEND] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_SIMP_TAC[LH_PREFIX_TABLE;LH_BUILD;LH_ARITHMETIC_EMPTY]; REWRITE_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_arithmetic_prefix (k:num->A->bool) raw (lh_block_handler k next) limit l`
    ASSUME_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_ELIM) o
    CONJUNCT1 o GEN_REWRITE_RULE I [LH_ARITHMETIC_PREFIX]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[LH_FOLD_APPEND;LH_PROGRAM_APPEND;ALL_APPEND]) THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[LH_ARITHMETIC_PREFIX;LH_REALIZED_PREFIX;LH_READY_PREFIX]]);;

let LH_ARITHMETIC_HISTORY_SOUND = prove
 (`!k:num->A->bool raw limit l.
    let handler = lh_block_handler k (lh_primitive_update k (\e w t. w)) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ax k raw handler [] (lh_initial k) l /\
    ALL lh_arithmetic_record l
    ==> lh_arithmetic_prefix k raw handler limit l /\ lh_live k e w /\
        lh_predicate_complete k w e /\
        (!m r cap g x y t. lh_derives e m r cap (lh_eq g x y t) ==> lh_holds k w r g x y t) /\
        (!xs ys. l = APPEND xs ys ==>
          lh_arithmetic_prefix k raw handler limit xs /\
          lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs) w)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ACCEPTED_RESULT) THEN
  EXISTS_TAC `lh_arithmetic_record` THEN ASM_REWRITE_TAC[] THEN
  MATCH_ACCEPT_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ARITHMETIC_ADVANCE));;
