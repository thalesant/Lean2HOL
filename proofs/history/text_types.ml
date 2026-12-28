let LH_CHARACTER_TYPE = new_definition
 `lh_character_type (k:num->A->bool) c = lh_text_type k c (IMAGE (\n. [n]) lh_scalar)`;;

let LH_CHARACTER = new_definition
 `lh_character (k:num->A->bool) c n = lh_text_node k c [n]`;;

let LH_STRING_TYPE = new_definition
 `lh_string_type (k:num->A->bool) c = lh_text_type k c {ns | ALL lh_scalar ns}`;;

let LH_TEXT_TYPES = prove
 (`!k:num->A->bool c. oc_sizes k ==>
    lh_character_type k c IN lh_class k 1 /\ lh_string_type k c IN lh_class k 1 /\
    (!n. lh_character k c n IN lh_el k (lh_character_type k c) <=> lh_scalar n) /\
    (!ns. lh_text_node k c ns IN lh_el k (lh_string_type k c) <=> ALL lh_scalar ns) /\
    (!m n. lh_character k c m = lh_character k c n <=> m = n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LH_CHARACTER;LH_CHARACTER_TYPE;LH_STRING_TYPE;LH_TEXT_TYPE_LAWS;
    IN_IMAGE; IN_ELIM_THM; LH_TEXT_NODE_EQ; CONS_11; IN_IMAGE; UNWIND_THM1; UNWIND_THM2] THEN REWRITE_TAC[IN]);;

let LH_SCALAR_ZERO = prove
 (`lh_scalar 0`, REWRITE_TAC[LH_SCALAR] THEN CONV_TAC NUM_REDUCE_CONV);;

let LH_TEXT_PACKED = prove
 (`!ns k:num->A->bool c. oc_sizes k ==>
    (ALL (\x. x IN lh_el k (lh_character_type k c)) (MAP (lh_character k c) ns) <=>
     ALL lh_scalar ns)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;MAP] THEN ASM_SIMP_TAC[LH_TEXT_TYPES]);;

let LH_CHARACTER_MAP = prove
 (`!k:num->A->bool c ns ms. oc_sizes k ==>
    (MAP (lh_character k c) ns = MAP (lh_character k c) ms <=> ns = ms)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `lh_character (k:num->A->bool) c` INJECTIVE_MAP) THEN
  ASM_SIMP_TAC[LH_TEXT_TYPES] THEN MESON_TAC[]);;
