let LH_HEADER_MARK_MASK = prove
 (`!m k:num->A->bool N b a n.
    lh_mask N a (lh_header_mark k N b a n m) = lh_header_mark k N b a n m`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC;
    ALL_TAC] THEN REWRITE_TAC[LH_HEADER_MARK; LH_MARKER; LH_MASK] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let LH_HEADER_MARK_STEP = prove
 (`!k:num->A->bool N b a n m x s.
    ~N a /\ lh_admissible N x s ==>
    lh_ask (lh_header_mark k N b a n (SUC m)) x s =
    lh_header_mark k N b (lh_app k a x) n m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_HEADER_MARK; LH_MASK] THEN
  ASM_SIMP_TAC[LH_ASK_TABULATE; IN_UNIV; LH_FLOW_BASE]);;

let LH_PARAMETER_MARKS = prove
 (`!xs k:num->A->bool w r N J G d h f b n.
    (!i. lh_admissible N (d i) (h i)) /\
    lh_clear N (lh_eval k w r d) f xs /\
    lh_notes k w r N J G d h f =
      lh_header_mark k N b (lh_eval k w r d f) n (LENGTH xs)
    ==> lh_notes k w r N J G d h (lh_apps f xs) =
        lh_marker k N b [] (lh_eval k w r d (lh_apps f xs)) n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_APPS; LENGTH; LH_CLEAR] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_HEADER_MARK]; FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LH_NOTES; LH_EVAL; LH_HEADER_MARK_STEP; LH_NOTES_ADMISSIBLE;
                 LH_HEADER_MARK_MASK]]);;

let LH_CLEAR_APPEND = prove
 (`!xs N:A->bool E f ys.
    lh_clear N E f (APPEND xs ys) ==>
    lh_clear N E f xs /\ lh_clear N E (lh_apps f xs) ys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_CLEAR; APPEND; LH_APPS] THENL
   [REPEAT GEN_TAC THEN SPEC_TAC(`ys:lh_term list`,`ys:lh_term list`) THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[LH_CLEAR] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;
