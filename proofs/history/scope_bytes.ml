let LH_SCOPE_BYTES = prove
 (`!k:num->A->bool xs limit e exp v w r N J P G d h.
    let old = lh_record_run [] xs in
    lh_program lh_catalog limit [] xs /\ lh_stable_roles old e /\ lh_static old exp /\
    lh_agrees (lh_vocab old) v w /\ (!z. z IN lh_vocab old ==> G z = P z) /\
    (lh_present e lh_text_roles ==> lh_string_notes k v e r N J P d h)
    ==> lh_present exp lh_text_roles ==> lh_string_notes k w exp r N J G d h`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_STRING_NOTES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_TAC THEN GEN_TAC THEN
  let old = `lh_record_run [] xs` in
  MP_TAC(SPECL [old;`e:lh_item list`;`exp:lh_item list`;`lh_scalars bs`] LH_STABLE_TEXT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `lh_bytes bs IN lh_vocab (lh_record_run [] xs)` ASSUME_TAC THENL
   [REWRITE_TAC[LH_VOCAB; IN_ELIM_THM; GSYM LH_TEXT_ROLES] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`lh_vocab (lh_record_run [] xs)`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `w:lh_symbol->A list->A`;`r:num->num`;`N:A->bool`;`J:num->num`;`J:num->num`;
    `P:lh_symbol->A lh_note->bool`;`G:lh_symbol->A lh_note->bool`] LH_NOTES_AGREE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
    `r:num->num`;`bs:num list`] LH_BYTE_SUPPORT) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;
