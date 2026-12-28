let LH_ENCODE_TEXT = new_definition
 `lh_encode_text (k:num->A->bool) c z f ns =
    lh_list_embed k z f (MAP (lh_character k c) ns)`;;

let LH_ENCODE_TEXT_IN = prove
 (`!k:num->A->bool c owner l z f ns.
    oc_sizes k /\ lh_list_model k 0 (lh_character_type k c) owner l z f /\ ALL lh_scalar ns
    ==> lh_encode_text k c z f ns IN lh_el k l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_ENCODE_TEXT] THEN
  MATCH_MP_TAC LH_LIST_EMBED_IN THEN
  MAP_EVERY EXISTS_TAC [`0`;`lh_character_type (k:num->A->bool) c`;`owner:num`] THEN
  ASM_SIMP_TAC[LH_TEXT_PACKED]);;

let LH_ENCODE_TEXT_EQ = prove
 (`!k:num->A->bool c owner l z f ns ms.
    oc_sizes k /\ lh_list_model k 0 (lh_character_type k c) owner l z f /\
    ALL lh_scalar ns /\ ALL lh_scalar ms
    ==> (lh_encode_text k c z f ns = lh_encode_text k c z f ms <=> ns = ms)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_ENCODE_TEXT] THEN
  MP_TAC(ISPECL [`MAP (lh_character (k:num->A->bool) c) ns`;
    `MAP (lh_character (k:num->A->bool) c) ms`;`k:num->A->bool`;`0`;
    `lh_character_type (k:num->A->bool) c`;`owner:num`;`l:A`;`z:A`;`f:A`] LH_LIST_EMBED_INJECTIVE) THEN
  ASM_SIMP_TAC[LH_TEXT_PACKED;LH_CHARACTER_MAP]);;

let LH_READ_TEXT = new_definition
 `lh_read_text (k:num->A->bool) c z f x =
    if ?ns. ALL lh_scalar ns /\ x = lh_encode_text k c z f ns
    then @ns. ALL lh_scalar ns /\ x = lh_encode_text k c z f ns
    else []`;;

let LH_READ_TEXT_LEGAL = prove
 (`!k:num->A->bool c z f x. ALL lh_scalar (lh_read_text k c z f x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_READ_TEXT] THEN COND_CASES_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o SELECT_RULE); REWRITE_TAC[ALL]]);;

let LH_READ_TEXT_AT = prove
 (`!k:num->A->bool c owner l z f ns.
    oc_sizes k /\ lh_list_model k 0 (lh_character_type k c) owner l z f /\ ALL lh_scalar ns
    ==> lh_read_text k c z f (lh_encode_text k c z f ns) = ns`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_READ_TEXT] THEN
  COND_CASES_TAC THENL [MATCH_MP_TAC SELECT_UNIQUE THEN GEN_TAC THEN BETA_TAC;
    ASM_MESON_TAC[]] THEN EQ_TAC THENL [STRIP_TAC; ASM_MESON_TAC[]] THEN
  ASM_MESON_TAC[LH_ENCODE_TEXT_EQ]);;
