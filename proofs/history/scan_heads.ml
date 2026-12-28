(* Which public calls can give the temporary private head nonempty
   records? The earlier comparison uses an empty selection. *)
let LH_SCAN_HEADS = new_definition
 `lh_scan_heads (G:lh_symbol->A lh_note->bool) r e (p:lh_level list#num) q hits pick <=>
    (!f gs us. lh_older e f gs ==> G (lh_global f (MAP (lh_leval r) us)) = {}) /\
    (!gs us qs f n zs.
       MEM (lh_found (lh_nested gs us qs) f n zs) hits /\ ~pick (lh_call f us qs)
       ==> G (lh_global (q (lh_nested gs us qs) f) (MAP (lh_leval r) (FST p))) = {})`;;

let LH_NO_TARGET = new_definition
 `lh_no_target pick n t <=> !B. pick B ==> ~lh_under n t B`;;

let LH_SCANNED_VALUE = prove
 (`!k:num->A->bool w r e s p q hits base n t d.
    ALL (lh_hit_value k w r base p q) hits /\ lh_visits_in e s p q hits n t /\
    lh_shifted base n d
    ==> lh_eval k w r d (lh_scanned_term e s p q n t) = lh_eval k w r d t`,
  REWRITE_TAC[LH_SCANNED_TERM; LH_VISITS_IN; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`base:num->A`;`t:lh_term`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `r:num->num`;`e:lh_item list`;`s:num list`;`p:lh_level list#num`;`q:lh_instance->num->num`;
    `n:num`;`d:num->A`;`[]:lh_term list`;`[]:lh_term list`] LH_WALK_EVAL) THEN
  ASM_REWRITE_TAC[LH_APPS; GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let LH_ZERO_HEAD = prove
 (`!k:num->A->bool w r N J G d h f us xs.
    G (lh_global f (MAP (lh_leval r) us)) = {}
    ==> lh_notes k w r N J G d h (lh_call f us xs) = {}`,
  REWRITE_TAC[LH_CALL] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_RIGID_HEAD THEN ASM_REWRITE_TAC[LH_NOTES; LH_MASK] THEN
  COND_CASES_TAC THEN REFL_TAC);;

let LH_UNSELECTED_HIT = prove
 (`!k:num->A->bool w r N J G d h e s p q hits pick n t B.
    lh_scan_heads G r e p q hits pick /\ lh_visits_in e s p q hits n t /\
    lh_appears e s p q n t B /\ ~pick B
    ==> lh_notes k w r N J G d h (lh_scanned_term e s p q n t) = {} /\
        lh_notes k w r N J G d h t = {}`,
  REWRITE_TAC[LH_SCAN_HEADS; LH_VISITS_IN; LH_APPEARS; LH_EXACT_HIT; LH_SCANNED_TERM;
    LET_DEF; LET_END_DEF; LH_WEAKEN_CALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_older e f gs` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_WALK_ARITY) THEN MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq (concl th) &&
      is_comb (lhs(concl th)) && rator(lhs(concl th)) =
        `SND:lh_hit list#lh_term->lh_term`)) THEN
    MATCH_MP_TAC LH_ZERO_HEAD THEN ASM_MESON_TAC[];
    SUBST1_TAC (ASSUME `t = lh_call f us (MAP (lh_weaken n) qs)`) THEN
    MATCH_MP_TAC LH_ZERO_HEAD THEN ASM_MESON_TAC[]]);;

let LH_SCAN_UNSELECTED = prove
 (`!k:num->A->bool w r N J G d h e s p q hits pick n a x fs ps keys.
    let U = lh_scanned_term e s p q n and R = lh_notes k w r N J G d h in
    lh_discovery e s p q fs ps keys hits /\ lh_scan_heads G r e p q hits pick /\
    lh_visits_in e s p q hits n (lh_apply a x) /\
    (!B. lh_appears e s p q n (lh_apply a x) B ==> ~pick B)
    ==> U (lh_apply a x) = lh_apply (U a) (U x) \/
        R (U (lh_apply a x)) = {} /\ R (lh_apply a x) = {}`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?B. lh_appears e s p q n (lh_apply a x) B` THENL
   [DISJ2_TAC THEN ASM_MESON_TAC[LH_UNSELECTED_HIT];
    DISJ1_TAC THEN REWRITE_TAC[LH_SCANNED_TERM] THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SCAN_AT_NODE) THEN
    ASM_MESON_TAC[LH_VISITS_IN]]);;
