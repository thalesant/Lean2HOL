let LH_LIST_AT_CHAR = new_definition
 `lh_list_at_char (k:num->A->bool) w e op =
    lh_app k (w (lh_global (lh_id_of e op) [0]) []) (lh_val w e lh_r_char)`;;

let LH_SCALAR_LIST = new_definition
 `lh_scalar_list (k:num->A->bool) w e (en:num->A) ns =
    ITLIST (\n xs. lh_twice k (lh_list_at_char k w e lh_r_cons)
       (lh_app k (lh_val w e lh_r_ofnat) (en n)) xs) ns (lh_list_at_char k w e lh_r_nil)`;;

let LH_STRINGS = new_definition
 `lh_strings (k:num->A->bool) w e en <=>
    lh_val w e lh_r_char IN lh_class k 1 /\
    lh_val w e lh_r_str IN lh_class k 1 /\
    lh_list_at_char k w e lh_r_list IN lh_class k 1 /\
    lh_val w e lh_r_ofnat IN lh_el k (lh_arrow k (lh_val w e lh_r_nat) (lh_val w e lh_r_char)) /\
    lh_val w e lh_r_oflist IN lh_el k (lh_arrow k (lh_list_at_char k w e lh_r_list)
                                                   (lh_val w e lh_r_str)) /\
    lh_list_at_char k w e lh_r_nil IN lh_el k (lh_list_at_char k w e lh_r_list) /\
    (!c xs. c IN lh_el k (lh_val w e lh_r_char) /\ xs IN lh_el k (lh_list_at_char k w e lh_r_list)
         ==> lh_twice k (lh_list_at_char k w e lh_r_cons) c xs IN lh_el k (lh_list_at_char k w e lh_r_list)) /\
    (!bs. w (lh_bytes bs) [] = lh_app k (lh_val w e lh_r_oflist)
                                            (lh_scalar_list k w e en (lh_scalars bs)))`;;

let LH_CHARS_VALUE = prove
 (`!ns k:num->A->bool w e en r d. lh_numbers k w e en ==>
    lh_eval k w r d (lh_chars e ns) = lh_scalar_list k w e en ns`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_CHARS; LH_SCALAR_LIST; ITLIST; LH_TWICE;
    LH_LIST_AT_CHAR; LH_CALL; LH_APPS; LH_EVAL; LH_LEVAL; MAP; LH_SYM; LH_VAL] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;
    `w:lh_symbol->A list->A`;`e:lh_item list`;`en:num->A`;`r:num->num`;`d:num->A`]) THEN
  ASM_REWRITE_TAC[LH_CHARS; LH_SCALAR_LIST; LH_TWICE; LH_LIST_AT_CHAR; LH_CALL; LH_APPS; LH_SYM; LH_VAL] THEN
  DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC `lh_numbers (k:num->A->bool) w e en` THEN
  REWRITE_TAC[LH_NUMBERS] THEN SIMP_TAC[]);;

let LH_STRING_IN = prove
 (`!k:num->A->bool w e en. oc_sizes k /\ lh_numbers k w e en /\ lh_strings k w e en
    ==> !bs. w (lh_bytes bs) [] IN lh_el k (lh_val w e lh_r_str)`,
  REWRITE_TAC[LH_NUMBERS; LH_COORDS; LH_STRINGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!ns. lh_scalar_list (k:num->A->bool) w e en ns IN
                 lh_el k (lh_list_at_char k w e lh_r_list)` ASSUME_TAC THENL
   [REWRITE_TAC[LH_SCALAR_LIST] THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LH_ARROW_OUT THEN
    MAP_EVERY EXISTS_TAC [`1`;`1`;`lh_val (w:lh_symbol->A list->A) e lh_r_nat`] THEN ASM_SIMP_TAC[];
    GEN_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_ARROW_OUT THEN
    MAP_EVERY EXISTS_TAC [`1`;`1`;`lh_list_at_char (k:num->A->bool) w e lh_r_list`] THEN
    ASM_REWRITE_TAC[]]);;

let LH_TEXT_ROLES = new_definition
 `lh_text_roles = [lh_r_str;lh_r_oflist;lh_r_list;lh_r_nil;lh_r_cons;lh_r_char;lh_r_ofnat]`;;

let LH_LITERAL_VALUE = prove
 (`!k:num->A->bool w e en r g x y t.
    oc_sizes k /\ lh_numbers k w e en /\
    (lh_present e lh_text_roles ==> lh_strings k w e en) /\ lh_literal e x y t
    ==> lh_holds k w r g x y t`,
  REWRITE_TAC[LH_LITERAL; GSYM LH_TEXT_ROLES; LH_HOLDS; LH_SAT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[LH_EVAL; LH_EVAL_SYM] THENL
   [UNDISCH_TAC `lh_numbers (k:num->A->bool) w e en` THEN
    REWRITE_TAC[LH_NUMBERS; LH_COORDS] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    UNDISCH_TAC `lh_numbers (k:num->A->bool) w e en` THEN
    REWRITE_TAC[LH_NUMBERS; LH_COORDS] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `lh_strings (k:num->A->bool) w e en` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns:num list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
        `en:num->A`;`r:num->num`;`d:num->A`] LH_CHARS_VALUE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `lh_strings (k:num->A->bool) w e en` THEN REWRITE_TAC[LH_STRINGS] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_DECODE_UNIQUE];
      ASM_MESON_TAC[LH_STRING_IN]]]);;
