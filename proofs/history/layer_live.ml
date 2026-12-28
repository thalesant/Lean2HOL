let LH_SIGS_LIVE = prove
 (`!k:num->A->bool w v e items r.
   lh_live k e w /\ lh_indexed e /\ lh_only_sigs e items /\
   (!c n a m b. MEM (lh_sig c n a) items /\ MEM (lh_sig c m b) items ==> n = m) /\
   lh_prepared (APPEND e (lh_permit r items)) /\ lh_agrees (lh_vocab e) w v /\
   (!c n a s. MEM (lh_sig c n a) items ==> lh_meets k v s (lh_value_req c (list_of_seq r n) a))
   ==> lh_live k (APPEND e (lh_permit r items)) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_LIVE; LH_REALIZATION] THEN REPEAT GEN_TAC THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC LH_STATIC_USE THEN ASM_MESON_TAC[LH_ONLY_STATIC]] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`APPEND e (lh_permit r items)`;
    `r':num->num`] LH_MANIFEST_VALUES) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[LH_SIGNATURE; GSYM ALL_MEM; LH_MANIFEST_MEM] THEN
  X_GEN_TAC `j:lh_request` THEN DISCH_TAC THEN ASM_CASES_TAC `lh_export e j` THENL
   [MATCH_MP_TAC LH_MEETS_AGREE THEN MAP_EVERY EXISTS_TAC [`lh_vocab e`;`w:lh_symbol->A list->A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LH_LIVE; LH_PREPARED; LH_ENV_SUPPORT]; ASM_MESON_TAC[LH_LIVE_EXPORTS]];
    MP_TAC(SPECL [`e:lh_item list`;`items:lh_item list`;`r:num->num`;`j:lh_request`] LH_ONLY_EXPORT) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[LH_PREPARED; LH_LIVE]; ASM_MESON_TAC[]]]);;

let LH_SIGS_KEY = prove
 (`!k:num->A->bool w v e m r cap t c s. lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_form r cap (lh_derives e m r cap) [] t /\
    v (lh_global c (list_of_seq r m)) [] IN lh_el k (lh_eval k w r (\j. lh_star k) t)
    ==> lh_meets k v s (lh_value_req c (list_of_seq r m) t)`,
  REWRITE_TAC[LH_FORM; LH_TYPE_EQ; LH_MEETS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_SCOPED; ALL; LENGTH] o MATCH_MP LH_EQ_SUPPORT) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_EQUATION_KEYS o CONJ (ASSUME `lh_prepared e`)) THEN
  STRIP_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) v (lh_from_list (list_of_seq r m)) d t =
                lh_eval k w (lh_from_list (list_of_seq r m)) d t` SUBST1_TAC THENL
   [ASM_MESON_TAC[LH_EVAL_AGREE]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_KEY_EVAL] THEN
  MP_TAC(ISPECL [`t:lh_term`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
       `r:num->num`;`d:num->A`;`\j:num. lh_star (k:num->A->bool)`] LH_EVAL_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;
