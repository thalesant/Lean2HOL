let LH_PRIMITIVE_PARTITION = prove
 (`!e op n a. lh_prim_scheme e op n a
    ==> MEM op lh_ops \/ MEM op lh_text_ops \/ MEM op lh_quotient_roles`,
  REWRITE_TAC[LH_PRIM_SCHEME;LH_QUOT_SCHEME;LH_TEXT_OPS;LH_QUOTIENT_ROLES;MEM] THEN
  MESON_TAC[]);;

let LH_HISTORY_BUILTIN = prove
 (`!k:num->A->bool raw limit l t op c n a b.
    let handler = lh_block_handler k (lh_combined_update k) in
    let e = lh_record_run [] l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> DISJ_CASES_TAC(MATCH_MP LH_PRIMITIVE_PARTITION
    (el 1 (CONJUNCTS (MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_PAGES) (CONJ p q))))))) THENL
   [ALL_TAC; FIRST_X_ASSUM DISJ_CASES_TAC] THENL
   [REWRITE_TAC[LH_COMBINED_UPDATE] THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TEXT_ADVANCE);
    REWRITE_TAC[LH_COMBINED_UPDATE] THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TEXT_ADVANCE);
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_QUOTIENT) THEN
    MAP_EVERY EXISTS_TAC [`op:lh_role`;`c:num`;`n:num`;`a:lh_term`;`b:lh_body`] THEN
    ASM_REWRITE_TAC[] THEN NO_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_COMBINED_UPDATE]) THEN
  ASM_REWRITE_TAC[LH_RAW_TEST;distinctness "lh_tx";LH_TEXT_RECORD;LH_ARITHMETIC_RECORD] THEN
  ASM_MESON_TAC[]);;

let LH_COMBINED_ADVANCE = prove
 (`!k:num->A->bool raw limit l t.
    let handler = lh_block_handler k (lh_combined_update k) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    lh_raw_test k w raw (lh_contribution t) (FST t)
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `lh_before_builtins t` THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_COMBINED_UPDATE]) THEN REWRITE_TAC[LH_COMBINED_UPDATE] THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TEXT_ADVANCE) THEN
    ASM_REWRITE_TAC[LH_TEXT_RECORD;LH_ARITHMETIC_RECORD]; ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_BUILTIN) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~lh_before_builtins t` THEN
  REWRITE_TAC[LH_BEFORE_BUILTINS;LH_INDUCTIVE_RECORD;LH_PLAIN] THEN
  MESON_TAC[cases "lh_tx"]);;

let LH_COMBINED_HISTORY_SOUND = prove
 (`!k:num->A->bool raw limit l.
    let handler = lh_block_handler k (lh_combined_update k) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ax k raw handler [] (lh_initial k) l
    ==> lh_arithmetic_prefix k raw handler limit l /\ lh_live k e w /\
        lh_predicate_complete k w e /\
        (!m r cap g x y t. lh_derives e m r cap (lh_eq g x y t) ==> lh_holds k w r g x y t) /\
        (!xs ys. l = APPEND xs ys ==>
          lh_arithmetic_prefix k raw handler limit xs /\
          lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs) w)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ACCEPTED_RESULT) THEN
  EXISTS_TAC `\t:lh_tx#lh_item list#(lh_item list)list. T` THEN ASM_REWRITE_TAC[ALL_T] THEN
  MATCH_ACCEPT_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_COMBINED_ADVANCE));;
