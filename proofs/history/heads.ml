let LH_SET_HEADERS = new_definition
 `lh_set_headers (k:num->A->bool) w r m fs f z (xs:A list) =
    if ?i. i < LENGTH fs /\ z = lh_global (lh_name (EL i fs)) (list_of_seq r m)
    then lh_header_value k w r fs (@i. i < LENGTH fs /\
            z = lh_global (lh_name (EL i fs)) (list_of_seq r m)) f
    else w z xs`;;

let LH_FRESH_HEADER_AT = prove
 (`!e fs i. lh_fresh e (lh_names fs) /\ i < LENGTH fs ==> lh_fresh e [lh_name (EL i fs)]`,
  REWRITE_TAC[LH_FRESH_ONE; LH_FRESH; LH_NAMES; MEM_APPEND] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN DISJ1_TAC THEN
  REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `EL i (fs:lh_family list)` THEN ASM_SIMP_TAC[MEM_EL]);;

let LH_SET_OLD = prove
 (`!k:num->A->bool w r m fs f e.
    lh_prepared e /\ lh_fresh e (lh_names fs) ==>
    lh_agrees (lh_vocab e) w (lh_set_headers k w r m fs f)`,
  REWRITE_TAC[LH_PREPARED; LH_REGISTER; LH_AGREES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; LH_SET_HEADERS] THEN GEN_TAC THEN COND_CASES_TAC THENL [ALL_TAC; REFL_TAC] THEN
  FIRST_X_ASSUM (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `lh_fresh e [lh_name (EL i fs)]` MP_TAC THENL
   [ASM_MESON_TAC[LH_FRESH_HEADER_AT];
    ASM_MESON_TAC[LH_FRESH_KEY]]);;

let LH_SET_AT = prove
 (`!k:num->A->bool w r m fs f e i.
   lh_fresh e (lh_names fs) /\ i < LENGTH fs ==>
   lh_set_headers k w r m fs f (lh_global (lh_name (EL i fs)) (list_of_seq r m)) [] =
      lh_header_value k w r fs i f`,
  REWRITE_TAC[LH_FRESH; LH_NAMES; PAIRWISE_APPEND; LH_SET_HEADERS; LH_SYMBOL_INJ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `(@j. j < LENGTH fs /\ lh_name (EL i fs) = lh_name (EL j fs)) = i`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN BETA_TAC THEN GEN_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        (ISPEC `MAP lh_name fs` LH_DISTINCT_EL)) THEN ASM_SIMP_TAC[LENGTH_MAP; EL_MAP];
      ASM_MESON_TAC[]];
    REFL_TAC]);;
