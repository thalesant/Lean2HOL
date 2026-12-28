let LH_BRANCH_BOUND = prove
 (`!zs k:num->A->bool v l d x n u i es ts.
    oc_sizes k /\ 0 < l /\ lh_layout k v l d zs /\ x IN lh_choices k v d zs /\
    lh_branch_at k d zs x n u i es ts
    ==> lh_bounded k v l u es`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_BRANCH_AT]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_LAYOUT; LH_CHOICES; LH_SLOT_CASE; LH_BRANCH_AT; LH_IN_SIGMA] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `lh_valid (k:num->A->bool) x' /\ lh_valid k y` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_VISIBLE_SIZE; LH_CHOICES_SMALL; LH_SMALL_IN; LH_STAGE_VALID];
      UNDISCH_TAC `lh_branch_at (k:num->A->bool) (lh_push (FST (lh_unpair k x)) d)
           t (SND (lh_unpair k x)) p u i es ts` THEN
      ASM_SIMP_TAC[LH_UNPAIR_PAIR] THEN ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;
