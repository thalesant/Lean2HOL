let LH_TEXT_CONVERSIONS = new_definition
 `lh_text_conversions (k:num->A->bool) w e en <=>
    lh_val w e lh_r_char = lh_character_type k (lh_id_of e lh_r_char) /\
    lh_val w e lh_r_str = lh_string_type k (lh_id_of e lh_r_str) /\
    lh_val w e lh_r_ofnat =
      lh_to_character k (lh_id_of e lh_r_char) (lh_val w e lh_r_nat) en /\
    lh_val w e lh_r_oflist =
      lh_to_string k (lh_id_of e lh_r_char) (lh_id_of e lh_r_str)
        (lh_list_at_char k w e lh_r_list) (lh_list_at_char k w e lh_r_nil)
        (lh_list_at_char k w e lh_r_cons)`;;

let LH_NORMAL_SCALARS = new_definition
 `lh_normal_scalars ns = MAP (\n. if lh_scalar n then n else 0) ns`;;

let LH_NORMAL_SCALAR_LAWS = prove
 (`!ns. ALL lh_scalar (lh_normal_scalars ns) /\
        (ALL lh_scalar ns ==> lh_normal_scalars ns = ns)`,
  REWRITE_TAC[LH_NORMAL_SCALARS] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; MAP] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[LH_SCALAR_ZERO]);;

let LH_BYTE_VALUE = new_definition
 `lh_byte_value (k:num->A->bool) e bs =
    lh_text_node k (lh_id_of e lh_r_str) (lh_normal_scalars (lh_scalars bs))`;;

let LH_BYTE_VALUE_AT = prove
 (`!k:num->A->bool e bs ns. lh_decode_bytes bs ns ==>
    lh_byte_value k e bs = lh_text_node k (lh_id_of e lh_r_str) ns`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_DECODE_UNIQUE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_DECODE_BYTES]) THEN
  ASM_SIMP_TAC[LH_BYTE_VALUE;LH_NORMAL_SCALAR_LAWS]);;

let LH_CHARACTER_LIST = new_definition
 `lh_character_list (k:num->A->bool) w e <=>
    lh_list_model k 0 (lh_character_type k (lh_id_of e lh_r_char))
      (lh_id_of e lh_r_list) (lh_list_at_char k w e lh_r_list)
      (lh_list_at_char k w e lh_r_nil) (lh_list_at_char k w e lh_r_cons)`;;

let LH_HISTORY_CHARACTER_LIST = prove
 (`!k:num->A->bool y l limit.
    let e = lh_record_run [] l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ctor_data k y e /\
    lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
    MEM (lh_checked (lh_id_of e lh_r_list) [0]) e /\
    lh_val y e lh_r_char = lh_character_type k (lh_id_of e lh_r_char)
    ==> lh_character_list k y e`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_CHARACTER_LIST; LH_LIST_AT_CHAR] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_LIST) THEN
  EXISTS_TAC `limit:num` THEN ASM_SIMP_TAC[GSYM (num_CONV `1`);LH_TEXT_TYPES]);;

let LH_EXPAND_SCALARS = prove
 (`!k:num->A->bool w e en.
    oc_sizes k /\ lh_numbers k w e en /\ lh_text_conversions k w e en
    ==> !ns. lh_scalar_list k w e en ns =
      lh_encode_text k (lh_id_of e lh_r_char) (lh_list_at_char k w e lh_r_nil)
                     (lh_list_at_char k w e lh_r_cons) (lh_normal_scalars ns)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_NUMBERS;LH_TEXT_CONVERSIONS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_id_of e lh_r_char`;
    `lh_val (w:lh_symbol->A list->A) e lh_r_nat`;`en:num->A`] LH_TO_CHARACTER_LAWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[LH_SCALAR_LIST;LH_ENCODE_TEXT;LH_NORMAL_SCALARS;LH_LIST_EMBED] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST;MAP]);;

let LH_TEXT_CONVERSION_LAWS = prove
 (`!k:num->A->bool w e en.
    oc_sizes k /\ lh_numbers k w e en /\ lh_character_list k w e /\
    lh_text_conversions k w e en
    ==> lh_val w e lh_r_ofnat IN lh_el k (lh_arrow k (lh_val w e lh_r_nat) (lh_val w e lh_r_char)) /\
        lh_val w e lh_r_oflist IN lh_el k (lh_arrow k (lh_list_at_char k w e lh_r_list)
                                                (lh_val w e lh_r_str)) /\
        (!bs. lh_byte_value k e bs = lh_app k (lh_val w e lh_r_oflist)
                                    (lh_scalar_list k w e en (lh_scalars bs)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `w:lh_symbol->A list->A`;`e:lh_item list`;`en:num->A`]
    LH_EXPAND_SCALARS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_NUMBERS;LH_CHARACTER_LIST;LH_TEXT_CONVERSIONS]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_id_of e lh_r_char`;
    `lh_val (w:lh_symbol->A list->A) e lh_r_nat`;`en:num->A`] LH_TO_CHARACTER_LAWS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_id_of e lh_r_char`;`lh_id_of e lh_r_str`;
    `lh_id_of e lh_r_list`;`lh_list_at_char (k:num->A->bool) w e lh_r_list`;
    `lh_list_at_char (k:num->A->bool) w e lh_r_nil`;
    `lh_list_at_char (k:num->A->bool) w e lh_r_cons`] LH_TO_STRING_LAWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[LH_BYTE_VALUE;LH_NORMAL_SCALAR_LAWS]);;

let LH_TEXT_IMPLEMENTED = prove
 (`!k:num->A->bool w e en.
    oc_sizes k /\ lh_numbers k w e en /\ lh_character_list k w e /\
    lh_text_conversions k w e en /\
    (!bs. w (lh_bytes bs) [] = lh_byte_value k e bs)
    ==> lh_strings k w e en`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `w:lh_symbol->A list->A`;`e:lh_item list`;`en:num->A`]
    LH_TEXT_CONVERSION_LAWS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CHARACTER_LIST;LH_LIST_MODEL;LH_TEXT_CONVERSIONS;GSYM (num_CONV `1`)]) THEN
  ASM_SIMP_TAC[LH_STRINGS;LH_TEXT_TYPES]);;

let LH_HISTORY_STRINGS = prove
 (`!k:num->A->bool w l limit en.
    let e = lh_record_run [] l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ctor_data k w e /\
    lh_present e lh_text_roles /\ lh_numbers k w e en /\
    lh_text_conversions k w e en /\
    (!bs. w (lh_bytes bs) [] = lh_byte_value k e bs)
    ==> lh_strings k w e en`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_TEXT_IMPLEMENTED THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_CHARACTER_LIST) THEN
  EXISTS_TAC `limit:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[LH_TEXT_ROLES;LH_PRESENT;ALL]) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> MP_TAC(MATCH_MP
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TEXT_KEYS) (CONJ p q)))) THEN
  REWRITE_TAC[MEM] THEN ASM_MESON_TAC[LH_TEXT_CONVERSIONS]);;
