let LH_APPS_RENAME = prove
 (`!xs r f. lh_rename r (lh_apps f xs) =
     lh_apps (lh_rename r f) (MAP (lh_rename r) xs)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_APPS; LH_RENAME; MAP]);;

let LH_PREFIX_HEAD = prove
 (`!k:num->A->bool E c prefix D a f xs n.
    lh_catalogue k E c prefix D /\ c a /\ lh_apps f xs = prefix a
    ==> ?j us. FST (lh_tip (lh_weaken n f) []) = lh_const_tm j us`,
  REWRITE_TAC[LH_CATALOGUE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(c:num->bool) a`)) THEN
  DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN ASSUME_TAC)))) THEN
  SUBGOAL_THEN `?zs. f = lh_call f' us zs /\ CONS x xs' = APPEND zs xs`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC LH_SHORTER_CALL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[LH_CALL; LH_WEAKEN; LH_APPS_RENAME; LH_RENAME;
      LH_TIP_APPS; LH_TIP; FST] THEN MESON_TAC[]]);;

let LH_TEST_OTHER = prove
 (`!k:num->A->bool E c prefix D M g n t.
    lh_catalogue k E c prefix D /\
    (!j us. ~(FST (lh_tip t []) = lh_const_tm j us)) /\
    (!a. c a /\ lh_under n t (prefix a) /\ ~(t = lh_weaken n (prefix a)) ==> M a)
    ==> lh_test_arg c prefix D M g n t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a f xs. (c:num->bool) a /\ t = lh_weaken n f /\ lh_apps f xs = prefix a ==> F`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`E:lh_term->A`;`c:num->bool`;`prefix:num->lh_term`;
      `D:num->A list->bool`;`a:num`;`f:lh_term`;`xs:lh_term list`;`n:num`] LH_PREFIX_HEAD) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    REWRITE_TAC[LH_TEST_ARG] THEN ASM_MESON_TAC[CONJUNCT1 LH_APPS]]);;

let LH_TEST_LIFT = prove
 (`!c prefix D:num->A list->bool M g n t.
    lh_test_arg c prefix D M g (SUC n) (lh_rename SUC t) <=>
    lh_test_arg c prefix D M g n t`,
  REWRITE_TAC[LH_TEST_ARG] THEN
  SIMP_TAC[LH_UNDER_SKIP; LH_SKIP_EQ; MESON[LH_SKIP; LH_SKIP_ZERO] `!n. lh_skip n SUC`]);;

let LH_TEST_VARS = prove
 (`!k:num->A->bool E c prefix D M g s n.
    lh_catalogue k E c prefix D /\ lh_good_args c prefix D M g /\ (!i. g (s i))
    ==> !i. lh_test_arg c prefix D M g n (ITER n lh_lift s i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL [ASM_MESON_TAC[ITER; LH_GOOD_ARGS]; ALL_TAC] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; LH_LIFT_CLAUSES; LH_TEST_LIFT] THEN
  MATCH_MP_TAC LH_TEST_OTHER THEN
  MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`E:lh_term->A`] THEN
  ASM_REWRITE_TAC[LH_TIP; FST; LH_UNDER; distinctness "lh_term"] THEN MESON_TAC[]);;

let LH_ARGUMENT_FORM = prove
 (`!t k:num->A->bool E c prefix D M g names s n.
    lh_catalogue k E c prefix D /\ lh_good_args c prefix D M g /\
    (!a. c a /\ D a = {} ==> M a) /\ (!i. g (s i)) /\
    (!j us. ~MEM j names ==> g (lh_const_tm j us)) /\ lh_absent names t
    ==> lh_test_arg c prefix D M g n (lh_sub (ITER n lh_lift s) t)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_ABSENT; LH_SUB; GSYM(CONJUNCT2 ITER)] THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[LH_TEST_VARS];
    ALL_TAC;
    MP_TAC(ISPECL [`c:num->bool`;`prefix:num->lh_term`;`D:num->A list->bool`;
      `M:num->bool`;`g:lh_term->bool`;`n:num`;`lh_const_tm a0 a1`] LH_TEST_AT) THEN
    ASM_SIMP_TAC[LH_WEAKEN; LH_RENAME];
    MATCH_MP_TAC LH_TEST_APP THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`E:lh_term->A`;`names:num list`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LH_TEST_OTHER THEN
  MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`E:lh_term->A`] THEN
  ASM_REWRITE_TAC[LH_TIP; FST; LH_UNDER; distinctness "lh_term"] THEN
  REPEAT STRIP_TAC THEN TRY (FIRST_ASSUM CONTR_TAC) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    let ih = SPECL [`k:num->A->bool`;`E:lh_term->A`;`c:num->bool`;`prefix:num->lh_term`;
      `D:num->A list->bool`;`M:num->bool`;`g:lh_term->bool`;`names:num list`;`s:num->lh_term`] th in
    MP_TAC(SPEC `n:num` ih) THEN MP_TAC(SPEC `SUC n` ih))) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_TEST_ROOT]);;

(* Keep a depth witness for an external occurrence. A match of raw
   de Bruijn indices would be insufficient beneath a binder. *)
let LH_FROM_ARGS = new_definition
 `lh_from_args names s z <=>
    ?n t. lh_absent names t /\ lh_under n (lh_sub (ITER n lh_lift s) t) z`;;

let LH_SUPPLIED_GOOD = prove
 (`!k:num->A->bool E c prefix D M g names s a.
    lh_catalogue k E c prefix D /\ lh_good_args c prefix D M g /\
    (!j. c j /\ D j = {} ==> M j) /\ (!i. g (s i)) /\
    (!j us. ~MEM j names ==> g (lh_const_tm j us)) /\
    c a /\ lh_from_args names s (prefix a) ==> M a`,
  REWRITE_TAC[LH_FROM_ARGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_TEST_ROOT THEN MAP_EVERY EXISTS_TAC
    [`c:num->bool`;`prefix:num->lh_term`;`D:num->A list->bool`;`g:lh_term->bool`;
     `n:num`;`lh_sub (ITER n lh_lift s) t`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_ARGUMENT_FORM THEN MAP_EVERY EXISTS_TAC
    [`k:num->A->bool`;`E:lh_term->A`;`names:num list`] THEN ASM_REWRITE_TAC[]);;

let LH_ARG_ANY = prove
 (`!k:num->A->bool E c prefix D M g.
    lh_catalogue k E c prefix D /\ lh_good_args c prefix D M g /\
    (!a. c a /\ D a = {} ==> M a) /\ (!j us. g (lh_const_tm j us))
    ==> !t. g t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(ISPECL [`t:lh_term`;`k:num->A->bool`;`E:lh_term->A`;`c:num->bool`;
     `prefix:num->lh_term`;`D:num->A list->bool`;`M:num->bool`;`g:lh_term->bool`;
     `[]:num list`;`lh_var`;`0`] LH_ARGUMENT_FORM) THEN
  SUBGOAL_THEN `!i. (g:lh_term->bool) (lh_var i)` ASSUME_TAC THENL
   [GEN_TAC THEN UNDISCH_TAC `lh_good_args c prefix (D:num->A list->bool) M g` THEN
    REWRITE_TAC[LH_GOOD_ARGS] THEN DISCH_THEN(fun th -> GEN_REWRITE_TAC I [th]) THEN
    MATCH_MP_TAC LH_TEST_OTHER THEN MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`E:lh_term->A`] THEN
    ASM_REWRITE_TAC[LH_TIP; FST; LH_UNDER; distinctness "lh_term"] THEN MESON_TAC[];
    SUBGOAL_THEN `!u. lh_absent [] u` ASSUME_TAC THENL
     [MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_ABSENT; MEM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ITER; LH_SUB_ID; MEM] THEN ASM_MESON_TAC[LH_GOOD_ARGS]]);;

let LH_UNDER_ROOT = prove
 (`!t. lh_under 0 t t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_UNDER; LH_WEAKEN_ZERO]);;
