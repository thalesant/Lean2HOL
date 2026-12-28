let LH_TEXT_FUNCTION = prove
 (`!k:num->A->bool a b p. oc_sizes k /\ a IN lh_class k 1 /\ b IN lh_class k 1 /\
    (!x. x IN lh_el k a ==> p x IN lh_el k b)
    ==> lh_lam k a p IN lh_el k (lh_arrow k a b) /\
        (!x. x IN lh_el k a ==> lh_app k (lh_lam k a p) x = p x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_ARROW] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`1`;`1`;`a:A`;`\x:A. b:A`;`p:A->A`] LH_FUNCTION_VALUE) THEN
  ASM_SIMP_TAC[]);;

let LH_TO_CHARACTER = new_definition
 `lh_to_character (k:num->A->bool) c a en =
    lh_lam k a (\x. lh_character k c
      (if lh_scalar (lh_decode_num en x) then lh_decode_num en x else 0))`;;

let LH_TO_STRING = new_definition
 `lh_to_string (k:num->A->bool) c s l z f =
    lh_lam k l (\x. lh_text_node k s (lh_read_text k c z f x))`;;

let LH_TO_CHARACTER_LAWS = prove
 (`!k:num->A->bool c a en.
    oc_sizes k /\ a IN lh_class k 1 /\ lh_coords (lh_el k a) en
    ==> lh_to_character k c a en IN lh_el k (lh_arrow k a (lh_character_type k c)) /\
        (!n. lh_app k (lh_to_character k c a en) (en n) =
             lh_character k c (if lh_scalar n then n else 0))`,
  REWRITE_TAC[LH_COORDS;LH_TO_CHARACTER] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`a:A`;`lh_character_type (k:num->A->bool) c`;
    `\x:A. lh_character (k:num->A->bool) c
         (if lh_scalar (lh_decode_num en x) then lh_decode_num en x else 0)`] LH_TEXT_FUNCTION) THEN
  ASM_SIMP_TAC[LH_TEXT_TYPES] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LH_SCALAR_ZERO];
    STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let LH_TO_STRING_LAWS = prove
 (`!k:num->A->bool c s owner l z f.
    oc_sizes k /\ lh_list_model k 0 (lh_character_type k c) owner l z f
    ==> lh_to_string k c s l z f IN lh_el k (lh_arrow k l (lh_string_type k s)) /\
        (!ns. ALL lh_scalar ns ==>
          lh_app k (lh_to_string k c s l z f) (lh_encode_text k c z f ns) =
          lh_text_node k s ns)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_TO_STRING] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`l:A`;`lh_string_type (k:num->A->bool) s`;
    `\x:A. lh_text_node (k:num->A->bool) s (lh_read_text k c z f x)`] LH_TEXT_FUNCTION) THEN
  SUBGOAL_THEN `l IN lh_class (k:num->A->bool) 1` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIST_MODEL;num_CONV `1`]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_TEXT_TYPES;LH_READ_TEXT_LEGAL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lh_encode_text (k:num->A->bool) c z f ns IN lh_el k l` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_ENCODE_TEXT_IN]; ASM_SIMP_TAC[] THEN ASM_MESON_TAC[LH_READ_TEXT_AT]]);;
