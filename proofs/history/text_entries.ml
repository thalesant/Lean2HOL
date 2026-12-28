let LH_TEXT_ENTRIES = new_definition
 `lh_text_entries (k:num->A->bool) w e <=>
    !op. MEM op lh_text_ops /\ lh_present e [op]
         ==> lh_val w e op = lh_text_value k w e op (lh_id_of e op)`;;

let LH_TEXT_ENTRIES_AT = prove
 (`!k:num->A->bool raw fallback limit l.
    let handler = lh_block_handler k (lh_primitive_update k (lh_text_update k fallback)) in
    lh_table_history k raw handler limit l ==>
    lh_text_entries k (lh_prefix_table k raw handler l) (lh_record_run [] l)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_TEXT_ENTRIES] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_TEXT_VALUE) THEN ASM_MESON_TAC[]);;

let LH_TEXT_TYPE_ENTRIES = prove
 (`!k:num->A->bool w e. lh_text_entries k w e ==>
    (lh_present e [lh_r_char] ==> lh_val w e lh_r_char = lh_character_type k (lh_id_of e lh_r_char)) /\
    (lh_present e [lh_r_str] ==> lh_val w e lh_r_str = lh_string_type k (lh_id_of e lh_r_str))`,
  REWRITE_TAC[LH_TEXT_ENTRIES] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL [FIRST_X_ASSUM(MP_TAC o SPEC `lh_r_char`);FIRST_X_ASSUM(MP_TAC o SPEC `lh_r_str`)] THEN
  REWRITE_TAC[LH_TEXT_OPS;MEM;LH_TEXT_VALUE;distinctness "lh_role"]);;

let LH_TEXT_ENTRIES_FULL = prove
 (`!k:num->A->bool w e en.
    lh_text_entries k w e /\ lh_present e lh_text_roles /\ lh_numbers k w e en ==>
    lh_text_conversions k w e en`,
  REWRITE_TAC[LH_TEXT_ENTRIES;LH_TEXT_ROLES;LH_NUMBERS;LH_PRESENT;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\n. (w:lh_symbol->A list->A) (lh_number n) []) = en` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  REWRITE_TAC[LH_TEXT_CONVERSIONS] THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun op -> MP_TAC(SPEC op th))
    [`lh_r_char`;`lh_r_str`;`lh_r_ofnat`;`lh_r_oflist`]) THEN
  ASM_REWRITE_TAC[LH_TEXT_OPS;MEM;LH_TEXT_VALUE;distinctness "lh_role";ETA_AX] THEN SIMP_TAC[]);;

let LH_TEXT_TYPE_STATIC = prove
 (`!e op n a k:num->A->bool w r d s u.
    MEM op lh_text_ops /\ lh_prim_scheme e op n a ==>
    lh_eval k w r d a = lh_eval k w s u a`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LH_TEXT_SCHEME) THEN
  ASM_REWRITE_TAC[LH_TYPE_ONE;LH_ARR_TM;LH_EVAL;LH_LEVAL;LH_SYM;LH_WEAKEN;
    LH_RENAME;LH_CALL;LH_APPS;MAP]);;

let LH_TEXT_VALUE_IN = prove
 (`!k:num->A->bool w l limit t op c n a b r d.
    let e = lh_record_run [] l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_prepared e /\ lh_ctor_data k w e /\
    lh_has_arithmetic k w e /\ lh_text_entries k w e /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ MEM op lh_text_ops /\ lh_prim_scheme e op n a
    ==> lh_text_value k w e op c IN lh_el k (lh_eval k w r d a)`,
  let k = `k:num->A->bool` in
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_TEXT_TYPE_ENTRIES) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> STRIP_ASSUME_TAC(MATCH_MP LH_TEXT_SCHEME (CONJ p q)))) THEN
  ASM_SIMP_TAC[LH_TEXT_VALUE;LH_TYPE_ONE;LH_EVAL;LH_LEVAL;LH_EL_POINTS;
    distinctness "lh_role"; GSYM (num_CONV `1`); LH_TEXT_TYPES] THEN
  SUBGOAL_THEN `lh_present (lh_record_run [] l) [lh_r_char]` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PRESENT;ALL]; ALL_TAC; ASM_MESON_TAC[LH_PRESENT;ALL]; ALL_TAC] THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [LH_HAS_ARITHMETIC]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[LH_PRESENT;ALL]; ALL_TAC] THEN
    DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_OPERATIONS]
       o CONJUNCT1))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_NUMBERS]) THEN
    MP_TAC(ISPECL [k;`lh_id_of (lh_record_run [] l) lh_r_char`;
      `lh_val (w:lh_symbol->A list->A) (lh_record_run [] l) lh_r_nat`;`en:num->A`] LH_TO_CHARACTER_LAWS) THEN
    ASM_SIMP_TAC[ETA_AX;LH_ARR_TM;LH_WEAKEN;LH_RENAME;LH_SYM;LH_EVAL;MAP;GSYM LH_VAL;GSYM LH_ARROW];
    SUBGOAL_THEN `lh_present (lh_record_run [] l) [lh_r_str]` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_PRESENT;ALL]; ALL_TAC] THEN
    SUBGOAL_THEN `lh_character_list (k:num->A->bool) w (lh_record_run [] l)` MP_TAC THENL
     [MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_CHARACTER_LIST) THEN
      EXISTS_TAC `limit:num` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_OFLIST_KEY) THEN
      MAP_EVERY EXISTS_TAC [`limit:num`;`t:lh_tx#lh_item list#(lh_item list)list`;
        `c:num`;`n:num`;`a:lh_term`;`b:lh_body`] THEN ASM_MESON_TAC[];
      REWRITE_TAC[LH_CHARACTER_LIST] THEN DISCH_TAC] THEN
    FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> MP_TAC(MATCH_MP
      (ISPECL [k;`lh_id_of (lh_record_run [] l) lh_r_char`;
        `lh_id_of (lh_record_run [] l) lh_r_str`] LH_TO_STRING_LAWS) (CONJ p th)))) THEN
    ASM_SIMP_TAC[LH_ARR_TM;LH_WEAKEN;LH_RENAME;LH_SYM;LH_CALL;LH_APPS;LH_EVAL;
      LH_LEVAL;MAP;GSYM LH_VAL;GSYM LH_ARROW;LH_LIST_AT_CHAR]]);;
