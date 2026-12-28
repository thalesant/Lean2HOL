let LH_RESTRICT_DELTA = prove
 (`!k:num->A->bool v public N J u tag D P xs limit m r cap d h c us a j b.
    let old = lh_record_run [] xs in
    lh_program lh_catalog limit [] xs /\ lh_includes old public /\
    lh_issued_notes k v public N J u tag D P /\
    lh_decl old m r cap c us a /\ MEM (lh_delta c j b) old
    ==> P (lh_global c (MAP (lh_leval r) us)) =
         lh_notes k v r N J P d h (lh_inst (lh_actuals us) b) /\
        lh_reads (lh_vocab old) r (lh_inst (lh_actuals us) b)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`xs:(lh_tx#lh_item list#(lh_item list)list)list`,`l:(lh_tx#lh_item list#(lh_item list)list)list`;
    `limit:num`,`bound:num`] (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_DELTA_SUPPORT))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`lh_delta c j b`;`c:num`;`MAP (lh_leval r) us`] o
    CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_ISSUED_NOTES]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_INCLUDES; LH_RESOLVE_LEVELS]) THEN
  ASM_SIMP_TAC[LH_ENTRY_NAMES; MEM; LH_ITEM_INSTRUCTION; LH_NOTES_INST; LH_READS_INST;
    LH_RESOLVE_LEVELS] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC LH_NOTES_LOCAL THEN
  EXISTS_TAC `0` THEN ASM_REWRITE_TAC[LT]);;

let LH_SCOPE_DELTA = prove
 (`!k:num->A->bool v public N J u tag D P xs limit m r cap d h w G exp.
    let old = lh_record_run [] xs in
    lh_program lh_catalog limit [] xs /\ lh_includes old public /\
    lh_issued_notes k v public N J u tag D P /\ lh_prepared old /\
    lh_same_keys old exp /\ lh_active_names old exp /\ lh_static old exp /\
    lh_agrees (lh_vocab old) v w /\ (!z. z IN lh_vocab old ==> G z = P z)
    ==> !c j us b a. lh_decl exp m r cap c us a /\ MEM (lh_delta c j b) exp
        ==> G (lh_global c (MAP (lh_leval r) us)) =
            lh_notes k w r N J G d h (lh_inst (lh_actuals us) b)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_named (lh_record_run [] xs) c` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_ACTIVE_NAMES]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_decl (lh_record_run [] xs) m r cap c us a /\
    MEM (lh_delta c j b) (lh_record_run [] xs)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_STATIC; LH_SAME_KEYS]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RESTRICT_DELTA)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `lh_global c (MAP (lh_leval r) us) IN lh_vocab (lh_record_run [] xs)`
    ASSUME_TAC THENL
   [REWRITE_TAC[LH_VOCAB; IN_ELIM_THM] THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`c:num`;`MAP (lh_leval r) us`] THEN ASM_MESON_TAC[LH_DECL; LH_INSTANCE_OK];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lh_vocab (lh_record_run [] xs)`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `w:lh_symbol->A list->A`;`r:num->num`;`N:A->bool`;`J:num->num`;`J:num->num`;
    `P:lh_symbol->A lh_note->bool`;`G:lh_symbol->A lh_note->bool`] LH_NOTES_AGREE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC THEN ASM_SIMP_TAC[]]);;
