let LH_OLD_NOTES = prove
 (`!k:num->A->bool w r N J G d h e s p q hits fs ps keys base n t.
    lh_discovery e s p q fs ps keys hits /\ lh_scan_heads G r e p q hits (\z. F) /\
    ALL (lh_hit_value k w r base p q) hits /\ lh_visits_in e s p q hits n t /\
    lh_shifted base n d
    ==> lh_notes k w r N J G d h (lh_scanned_term e s p q n t) =
        lh_notes k w r N J G d h t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] LH_QUIET_SCAN) THEN
  MAP_EVERY EXISTS_TAC [`hits:lh_hit list`;`\z:lh_term. F`;`fs:lh_family list`;
     `ps:lh_entry list`;`keys:lh_instance list`;`base:num->A`] THEN
  ASM_REWRITE_TAC[LH_QUIET_SUBTERM; LH_NO_TARGET]);;

let LH_SUPPLIED_NOTES = prove
 (`!k:num->A->bool w r N J G d h e p q hits fs ps keys base n i names s rho later B.
    let t = lh_special_term s rho n (lh_var i) in
    lh_discovery e later p q fs ps keys hits /\ lh_scan_heads G r e p q hits (\z. z = B) /\
    ALL (lh_hit_value k w r base p q) hits /\ lh_visits_in e later p q hits n t /\
    lh_shifted base n d /\ ~lh_from_args names s B
    ==> lh_notes k w r N J G d h (lh_scanned_term e later p q n t) =
        lh_notes k w r N J G d h t`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] LH_QUIET_SCAN) THEN
  MAP_EVERY EXISTS_TAC [`hits:lh_hit list`;`\z:lh_term. z = B`;`fs:lh_family list`;
     `ps:lh_entry list`;`keys:lh_instance list`;`base:num->A`] THEN
  ASM_REWRITE_TAC[LH_QUIET_SUBTERM; LH_NO_TARGET] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE (RAND_CONV) [LH_FROM_ARGS]) THEN
  REWRITE_TAC[LH_SPECIAL_TERM; LH_INST; LH_MAP_LEVELS] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`;`lh_var i`]) THEN REWRITE_TAC[LH_ABSENT] THEN MESON_TAC[]);;

(* Saturate the selected header on the parameter stack once. A push
   inside a lambda may carry arbitrary notes. Weakening the complete
   prefix avoids imposing any extra condition on those later pushes. *)
let LH_SELECTED_HEADS = new_definition
 `lh_selected_heads (k:num->A->bool) w r N J G p q hits base B b count <=>
    !gs us qs f n zs.
      MEM (lh_found (lh_nested gs us qs) f n zs) hits /\ lh_call f us qs = B ==>
      let c = q (lh_nested gs us qs) f in
      let a = lh_const_tm c (FST p) in
      lh_clear N (lh_eval k w r base) a (lh_vars (SND p) 0) /\
      lh_notes k w r N J G base (\j. {}) a =
        lh_header_mark k N b (lh_eval k w r base a) count (SND p)`;;

let LH_SATURATED_TARGET = prove
 (`!k:num->A->bool w r N J G p q hits base B b count gs us qs f n zs.
    lh_selected_heads k w r N J G p q hits base B b count /\
    MEM (lh_found (lh_nested gs us qs) f n zs) hits /\ lh_call f us qs = B
    ==> lh_notes k w r N J G base (\j. {})
          (lh_call (q (lh_nested gs us qs) f) (FST p) (lh_vars (SND p) 0)) =
        lh_marker k N b [] (lh_eval k w r base
          (lh_call (q (lh_nested gs us qs) f) (FST p) (lh_vars (SND p) 0))) count`,
  REWRITE_TAC[LH_SELECTED_HEADS; LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`gs:lh_family list`;`us:lh_level list`;`qs:lh_term list`;
    `f:num`;`n:num`;`zs:lh_term list`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REWRITE_TAC[LH_CALL] THEN MATCH_MP_TAC LH_PARAMETER_MARKS THEN
  SUBGOAL_THEN `LENGTH (lh_vars (SND (p:lh_level list#num)) 0) = SND p` ASSUME_TAC THENL
   [REWRITE_TAC[LH_VARS; LENGTH_REVERSE; LENGTH_LIST_OF_SEQ]; ASM_REWRITE_TAC[LH_ADMISSIBLE]]);;

let LH_SHIFTED_MARKER = prove
 (`!k:num->A->bool w r N J G base B b count d h n f us l.
    lh_notes k w r N J G base (\j. {}) (lh_call f us (lh_vars l 0)) =
      lh_marker k N b [] (lh_eval k w r base (lh_call f us (lh_vars l 0))) count /\
    lh_shifted base n d /\ lh_shifted (\j. {}) n h /\
    lh_eval k w r d (lh_call f us (lh_vars l n)) = lh_eval k w r d (lh_weaken n B)
    ==> lh_notes k w r N J G d h (lh_call f us (lh_vars l n)) =
        lh_marker k N b [] (lh_eval k w r base B) count`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `lh_call f us (lh_vars l n) =
                lh_weaken n (lh_call f us (lh_vars l 0))` SUBST1_TAC THENL
   [REWRITE_TAC[LH_WEAKEN_CALL; LH_WEAKEN_VARS]; ALL_TAC] THEN
  REWRITE_TAC[LH_SHIFTED; LH_WEAKEN; LH_NOTES_RENAME; LH_EVAL_RENAME] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_SELECTED_NODE = prove
 (`!k:num->A->bool w r N J G e s p q hits base B b count n t d h.
    lh_selected_heads k w r N J G p q hits base B b count /\
    ALL (lh_hit_value k w r base p q) hits /\ lh_visits_in e s p q hits n t /\
    lh_shifted base n d /\ lh_shifted (\j. {}) n h /\ lh_appears e s p q n t B
    ==> lh_notes k w r N J G d h (lh_scanned_term e s p q n t) =
        lh_marker k N b [] (lh_eval k w r base B) count`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL LH_SCANNED_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LH_EXACT_HIT; LET_DEF; LET_END_DEF; GSYM LH_SCANNED_TERM] LH_APPEARS]) THEN
  FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq (concl th) &&
    lhs(concl th) = `lh_scanned_term e s p q n t`)) THEN
  MATCH_MP_TAC LH_SHIFTED_MARKER THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC LH_SATURATED_TARGET THEN
    MAP_EVERY EXISTS_TAC [`hits:lh_hit list`;`B:lh_term`;`n:num`;`MAP (lh_weaken n) qs`] THEN
    ASM_MESON_TAC[LH_VISITS_IN];
    ASM_MESON_TAC[]]);;
