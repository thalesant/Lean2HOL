let LH_PAINT_FREE_ARGS = prove
 (`!xs ys P g n cs. ALL2 (lh_painted P g n) xs ys /\
    ALL (lh_absent cs) xs /\ (!p. P p ==> ~lh_absent cs p)
    ==> ys = xs`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2; ALL; CONS_11] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_PAINT_ABSENT; FIRST_X_ASSUM MATCH_MP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`P:lh_term->bool`;`g:num`;`n:num`;`cs:num list`] THEN ASM_REWRITE_TAC[]);;

let LH_SPINE_CLEAR = prove
 (`!xs k:num->A->bool w r N J G d h f.
    (!i. lh_admissible N (d i) (h i)) /\
    ~(lh_notes k w r N J G d h (lh_apps f xs) = {})
    ==> lh_clear N (lh_eval k w r d) f xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_APPS; LH_CLEAR] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_NOTES_ADMISSIBLE; LH_ADMISSIBLE];
    CONJ_TAC THENL
     [SUBGOAL_THEN `~(lh_notes (k:num->A->bool) w r N J G d h' f = {})` MP_TAC THENL
       [MP_TAC(ISPECL [`CONS (h:lh_term) t`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
         `N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;`h':num->A lh_note->bool`;
         `f:lh_term`] LH_EMPTY_SPINE) THEN ASM_REWRITE_TAC[LH_APPS];
        ASM_MESON_TAC[LH_NOTES_ADMISSIBLE; LH_ADMISSIBLE]];
      ASM_MESON_TAC[]]]);;

let LH_PAINT_HEAD = prove
 (`!P g n c us as0 u k:num->A->bool w r N J G d h.
    lh_painted P g n (lh_call c us as0) u /\
    lh_notes k w r N J G d h (lh_const_tm c us) = {} /\
    ~(lh_notes k w r N J G d h u = {})
    ==> ?p bs cs ys. P p /\ as0 = APPEND bs cs /\ lh_call c us bs = lh_weaken n p /\
           ALL2 (lh_painted P g n) cs ys /\ u = lh_apps (lh_const_tm g []) ys`,
  REWRITE_TAC[LH_CALL] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_PAINT_SPINE) THEN REWRITE_TAC[LH_PAINTED] THEN
  ASM_MESON_TAC[LH_EMPTY_SPINE]);;
