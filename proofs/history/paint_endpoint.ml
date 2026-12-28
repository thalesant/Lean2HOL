(* A successful observation determines an actual cut in the parameter
   context. Its syntactic ownership is checked before reading indices. *)
let LH_PAINT_ENDPOINT = prove
 (`!k:num->A->bool w r N J G d h P g n names c us ps js u xs ds b is tag Q.
    lh_painted P g n (lh_call c us (APPEND ps js)) u /\
    (!p. P p ==> ~lh_absent names p) /\ ALL (lh_absent names) js /\
    (!p bs. P p /\ lh_call c us bs = lh_weaken n p /\
            (?zs. APPEND ps js = APPEND bs zs)
            ==> bs = ps /\ Q p /\
                lh_notes k w r N J G d h (lh_const_tm g []) =
                lh_marker k N tag [] (lh_eval k w r d (lh_const_tm g [])) (LENGTH js)) /\
    (!i. lh_admissible N (d i) (h i)) /\
    lh_notes k w r N J G d h (lh_const_tm c us) = {} /\
    lh_follow k (lh_notes k w r N J G d h u) xs ds b is
    ==> (?p. P p /\ Q p /\ lh_call c us ps = lh_weaken n p) /\
        xs = [] /\ ds = [] /\ b = tag /\ is = MAP (lh_eval k w r d) js`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(lh_notes (k:num->A->bool) w r N J G d h u = {})` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PURE_NO_END; LH_PURE_EMPTY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`P:lh_term->bool`;`g:num`;`n:num`;`c:num`;`us:lh_level list`;
    `APPEND (ps:lh_term list) js`;`u:lh_term`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `r:num->num`;`N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;
    `h:num->A lh_note->bool`] LH_PAINT_HEAD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:lh_term`;`bs:lh_term list`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(SUBST_ALL_TAC o SYM o GEN_REWRITE_RULE I [APPEND_LCANCEL]) THEN
  SUBGOAL_THEN `ys:lh_term list = js` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC LH_PAINT_FREE_ARGS THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [EXISTS_TAC `p:lh_term` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_clear N (lh_eval (k:num->A->bool) w r d) (lh_const_tm g []) js` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_SPINE_CLEAR THEN
    MAP_EVERY EXISTS_TAC [`J:num->num`;`G:lh_symbol->A lh_note->bool`;`h:num->A lh_note->bool`] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`js:lh_term list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;`h:num->A lh_note->bool`;
    `lh_const_tm g []`;`tag:num`;`[]:A list`] LH_SATURATE) THEN
  ASM_REWRITE_TAC[APPEND] THEN DISCH_TAC THEN
  UNDISCH_TAC `lh_follow (k:num->A->bool) (lh_notes k w r N J G d h u) xs ds b is` THEN
  ASM_REWRITE_TAC[LH_FOLLOW_END]);;
