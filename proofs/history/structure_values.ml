let LH_STRUCTURE_TAG = prove
 (`!e a c. lh_register e /\ lh_nominal e a /\ LENGTH (lh_ctors (lh_spec a)) = 1 /\
    c = HD (lh_ctors (lh_spec a))
    ==> lh_projection_tag e (lh_name (lh_owner a)) = lh_cname c`,
  REWRITE_TAC[LH_NOMINAL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (lh_ctors (lh_owner a)) = 1` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_MAP]; ALL_TAC] THEN
  MP_TAC(ISPEC `lh_ctors (lh_owner a)` list_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL [ASM_MESON_TAC[LENGTH; NOT_SUC; ONE]; ALL_TAC] THEN
  SUBGOAL_THEN `t = ([]:lh_ctor list)` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[LENGTH; ONE; SUC_INJ; LENGTH_EQ_NIL]; ALL_TAC] THEN
  MP_TAC(ISPEC `lh_ctors (lh_spec a)` list_CASES) THEN
  STRIP_TAC THENL [ASM_MESON_TAC[LENGTH; NOT_SUC; ONE]; ALL_TAC] THEN
  UNDISCH_TAC `MAP lh_cname (lh_ctors (lh_spec a)) = MAP lh_cname (lh_ctors (lh_owner a))` THEN
  ASM_REWRITE_TAC[MAP; CONS_11; HD] THEN ASM_MESON_TAC[LH_PROJECTION_TAG_AT]);;

let LH_STRUCTURE_VALUES = prove
 (`!k:num->A->bool u w r d old f a xs i.
    let E = lh_eval k w r d in
    lh_agrees (lh_vocab old) u w /\ lh_listed old f /\
    xs = list_of_seq (\j. lh_proj_tm (lh_name f) j a) i
    ==> lh_project_values u (lh_name f) (LENGTH xs) (E a) = MAP E xs`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. (u:lh_symbol->A list->A) (lh_projection (lh_name f) j) =
                   w (lh_projection (lh_name f) j)` ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [LH_AGREES]) THEN
    REWRITE_TAC[LH_VOCAB; IN_ELIM_THM] THEN REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN
    ASM_MESON_TAC[LH_LISTED; MEM_MAP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `lh_name f`;`i:num`;`a:lh_term`] LH_PROJECT_REBUILT) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PROJECT_VALUES]);;
