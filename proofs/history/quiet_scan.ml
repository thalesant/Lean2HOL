let LH_SCAN_APPLICATION_NOTES = prove
 (`!k:num->A->bool w r N J G d h e s p q hits pick n a x fs ps keys base.
    let U = lh_scanned_term e s p q n and R = lh_notes k w r N J G d h in
    lh_discovery e s p q fs ps keys hits /\ lh_scan_heads G r e p q hits pick /\
    ALL (lh_hit_value k w r base p q) hits /\ lh_shifted base n d /\
    lh_visits_in e s p q hits n (lh_apply a x) /\ lh_no_target pick n (lh_apply a x) /\
    R (U a) = R a /\ R (U x) = R x
    ==> R (U (lh_apply a x)) = R (lh_apply a x)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SCAN_UNSELECTED)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_SUPPLIED_NO_TARGET; LH_NO_TARGET]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. lh_visits_in e s p q hits n t ==>
       lh_eval (k:num->A->bool) w r d (lh_scanned_term e s p q n t) = lh_eval k w r d t` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_SCANNED_VALUE]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_VISITS_APPLY) THEN
  DISCH_THEN DISJ_CASES_TAC THENL [ASM_SIMP_TAC[LH_NOTES; LH_EVAL]; ASM_MESON_TAC[]]);;

let LH_SCAN_LAMBDA = prove
 (`(!e s p q n a b. lh_scanned_term e s p q n (lh_lam_tm a b) =
      lh_lam_tm (lh_scanned_term e s p q n a) (lh_scanned_term e s p q (SUC n) b)) /\
   (!e s p q n a b. lh_scanned_term e s p q n (lh_pi_tm a b) =
      lh_pi_tm (lh_scanned_term e s p q n a) (lh_scanned_term e s p q (SUC n) b)) /\
   (!e s p q n a x b. lh_scanned_term e s p q n (lh_let a x b) =
      lh_let (lh_scanned_term e s p q n a) (lh_scanned_term e s p q n x)
        (lh_scanned_term e s p q (SUC n) b)) /\
   (!e s p q n f i a. lh_scanned_term e s p q n (lh_proj_tm f i a) =
      lh_proj_tm f i (lh_scanned_term e s p q n a))`,
  REWRITE_TAC[LH_SCANNED_TERM; LH_WALK; LH_PAIR_WALK; LET_DEF; LET_END_DEF; SND; LH_APPS]);;

let LH_QUIET_SUBTERM = new_definition
 `lh_quiet_subterm e s p q hits pick n t <=>
    lh_visits_in e s p q hits n t /\ lh_no_target pick n t`;;

let LH_QUIET_PARTS = prove
 (`(!e s p q hits pick n a x.
    lh_quiet_subterm e s p q hits pick n (lh_apply a x)
    ==> lh_quiet_subterm e s p q hits pick n a /\ lh_quiet_subterm e s p q hits pick n x) /\
   (!e s p q hits pick n a b.
    lh_quiet_subterm e s p q hits pick n (lh_lam_tm a b)
    ==> lh_quiet_subterm e s p q hits pick n a /\ lh_quiet_subterm e s p q hits pick (SUC n) b) /\
   (!e s p q hits pick n a b.
    lh_quiet_subterm e s p q hits pick n (lh_pi_tm a b)
    ==> lh_quiet_subterm e s p q hits pick n a /\ lh_quiet_subterm e s p q hits pick (SUC n) b) /\
   (!e s p q hits pick n a x b.
    lh_quiet_subterm e s p q hits pick n (lh_let a x b)
    ==> lh_quiet_subterm e s p q hits pick n a /\ lh_quiet_subterm e s p q hits pick n x /\
        lh_quiet_subterm e s p q hits pick (SUC n) b) /\
   (!e s p q hits pick n f i a.
    lh_quiet_subterm e s p q hits pick n (lh_proj_tm f i a)
    ==> lh_quiet_subterm e s p q hits pick n a)`,
  REWRITE_TAC[LH_QUIET_SUBTERM; LH_NO_TARGET; LH_UNDER] THEN CONJ_TAC THENL
   [MESON_TAC[LH_VISITS_APPLY]; REWRITE_TAC[LH_VISITS_IN; LH_WALK; LH_PAIR_WALK; FST;
      LET_DEF; LET_END_DEF; MEM_APPEND] THEN MESON_TAC[]]);;

let LH_QUIET_SCAN = prove
 (`!k:num->A->bool w r N J G e s p q hits pick fs ps keys base.
    lh_discovery e s p q fs ps keys hits /\ lh_scan_heads G r e p q hits pick /\
    ALL (lh_hit_value k w r base p q) hits
    ==> !t n d h. lh_quiet_subterm e s p q hits pick n t /\ lh_shifted base n d
        ==> lh_notes k w r N J G d h (lh_scanned_term e s p q n t) =
            lh_notes k w r N J G d h t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t n d. lh_quiet_subterm e s p q hits pick n t /\ lh_shifted base n d
       ==> lh_eval (k:num->A->bool) w r d (lh_scanned_term e s p q n t) = lh_eval k w r d t`
    ASSUME_TAC THENL [ASM_MESON_TAC[LH_QUIET_SUBTERM; LH_SCANNED_VALUE]; ALL_TAC] THEN
  MATCH_MP_TAC LH_TERM_INDUCT THEN REPEAT CONJ_TAC THEN
  TRY (REWRITE_TAC[LH_SCANNED_TERM; LH_WALK_CONST] THEN
    REWRITE_TAC[LH_WALK; SND; LH_APPS] THEN NO_TAC) THEN
  REPEAT STRIP_TAC THEN
  FIRST (map (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) (CONJUNCTS LH_QUIET_PARTS)) THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SCAN_APPLICATION_NOTES) THEN
    MAP_EVERY EXISTS_TAC [`hits:lh_hit list`;`pick:lh_term->bool`;`fs:lh_family list`;`ps:lh_entry list`;
      `keys:lh_instance list`;`base:num->A`] THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[LH_QUIET_SUBTERM];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_SCAN_LAMBDA; LH_NOTES; LH_EVAL; LH_SHIFTED_PUSH]);;
