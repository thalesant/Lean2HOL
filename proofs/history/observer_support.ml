(* Truncate both local environments with the same syntactic substitution.
   This covers tabulations at all inputs without a typing premise. *)
let LH_NOTES_LOCAL = prove
 (`!k:num->A->bool w r N J G d p u q l t.
    lh_scope l t /\ (!i. i < l ==> d i = u i /\ p i = q i) ==>
    lh_notes k w r N J G d p t = lh_notes k w r N J G u q t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `s = \i. if i < l then lh_var i else lh_sort_tm lh_zero` THEN
  SUBGOAL_THEN `lh_sub s t = t` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `lh_sub lh_var t` THEN CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[LH_SUB_ID]] THEN
    MATCH_MP_TAC LH_SUB_AGREE THEN EXPAND_TAC "s" THEN
    ASM_MESON_TAC[LH_SCOPE_USES]; ALL_TAC] THEN
  GEN_REWRITE_TAC (BINOP_CONV o RAND_CONV) [GSYM(ASSUME `lh_sub s t = t`)] THEN
  REWRITE_TAC[LH_NOTES_SUB] THEN AP_THM_TAC THEN BINOP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN EXPAND_TAC "s" THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[LH_EVAL; LH_NOTES]);;

let LH_NOTES_GROUND = prove
 (`!t k:num->A->bool w s r N J G d p.
    lh_notes k w s N J G d p (lh_ground r t) = lh_notes k w r N J G d p t`,
  REWRITE_TAC[LH_GROUND] THEN MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_MAP_LEVELS; LH_NOTES; LH_NUMLEVEL_EVAL; GSYM MAP_o; o_DEF;
    ETA_AX; LH_EVAL; REWRITE_RULE[LH_GROUND; o_DEF] LH_EVAL_GROUND]);;

let LH_SCOPE_NOTES_AT = prove
 (`!k:num->A->bool w r b N J G d p u q n l t.
    lh_scope l t /\ lh_uscope n t /\ list_of_seq r n = list_of_seq b n /\
    (!i. i < l ==> d i = u i /\ p i = q i) ==>
    lh_notes k w r N J G d p t = lh_notes k w b N J G u q t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `lh_notes (k:num->A->bool) w r N J G u q t` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_NOTES_LOCAL THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `lh_ground r t = lh_ground b t`
      (MP_TAC o AP_TERM `lh_notes (k:num->A->bool) w r N J G u q`) THENL
     [ASM_MESON_TAC[LH_KEY_TERM]; REWRITE_TAC[LH_NOTES_GROUND]]]);;

(* The observer and evaluator may both change at unread symbols.
   Compare projection tags only at projections in the support. *)
let LH_NOTES_AGREE = prove
 (`!S k:num->A->bool w v r N J K G H.
    lh_agrees S w v /\ (!z. z IN S ==> G z = H z) /\
    (!f i. lh_projection f i IN S ==> J f = K f) ==>
    !t. lh_reads S r t ==>
      !d p. lh_notes k w r N J G d p t = lh_notes k v r N K H d p t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t. lh_reads S r t ==>
    !d. lh_eval (k:num->A->bool) w r d t = lh_eval k v r d t` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_EVAL_AGREE]; ALL_TAC] THEN
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_READS; LH_NOTES] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_READS]);;

let LH_NOTES_SUPPORT_AT = prove
 (`!S k:num->A->bool w v r b N J K G H d p u q n l t.
    lh_scope l t /\ lh_uscope n t /\ list_of_seq r n = list_of_seq b n /\
    (!i. i < l ==> d i = u i /\ p i = q i) /\
    lh_reads S r t /\ lh_agrees S w v /\ (!z. z IN S ==> G z = H z) /\
    (!f i. lh_projection f i IN S ==> J f = K f) ==>
    lh_eval k w r d t = lh_eval k v b u t /\
    lh_notes k w r N J G d p t = lh_notes k v b N K H u q t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `lh_eval (k:num->A->bool) v r d t` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LH_EVAL_AGREE];
      MATCH_MP_TAC LH_SCOPE_EVAL_AT THEN MAP_EVERY EXISTS_TAC [`n:num`;`l:num`] THEN
      ASM_SIMP_TAC[]];
    TRANS_TAC EQ_TRANS `lh_notes (k:num->A->bool) v r N K H d p t` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`S:lh_symbol->bool`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
        `v:lh_symbol->A list->A`;`r:num->num`;`N:A->bool`;`J:num->num`;`K:num->num`;
        `G:lh_symbol->A lh_note->bool`;`H:lh_symbol->A lh_note->bool`] LH_NOTES_AGREE)
      THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t:lh_term`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC LH_SCOPE_NOTES_AT THEN MAP_EVERY EXISTS_TAC [`n:num`;`l:num`] THEN
      ASM_REWRITE_TAC[]]]);;
