(* M a is the desired public-to-least inclusion for one member.
   g is called only on arguments of a completion with legal indices.
   Including the empty list of extra arguments repeats the root test. *)
let LH_TEST_ARG = new_definition
 `lh_test_arg (c:num->bool) prefix (D:num->A list->bool) M g n t <=>
    (!a. c a /\ lh_under n t (prefix a) ==> M a) /\
    (!a f xs. c a /\ t = lh_weaken n f /\ lh_apps f xs = prefix a /\
       ~(D a = {}) /\ ALL g xs ==> M a)`;;

let LH_GOOD_ARGS = new_definition
 `lh_good_args c prefix (D:num->A list->bool) M g <=>
    !t. g t <=> lh_test_arg c prefix D M g 0 t`;;

let LH_COMPLETION_AGREE = prove
 (`!k:num->A->bool E c prefix D t f g a xs.
    oc_sizes k /\ lh_catalogue k E c prefix D /\
    (!u. TC (lh_mem k) (E u) (E t) ==> (f u <=> g u)) /\
    c a /\ lh_apps t xs = prefix a /\ ~(D a = {})
    ==> (ALL f xs <=> ALL g xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\u. TC (lh_mem (k:num->A->bool)) ((E:lh_term->A) u) (E t)) xs` MP_TAC THENL
   [MATCH_MP_TAC LH_COMPLETION_DROP THEN
    MAP_EVERY EXISTS_TAC [`c:num->bool`;`prefix:num->lh_term`;`D:num->A list->bool`;`a:num`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]]);;

let LH_TEST_CONG = prove
 (`!c prefix D:num->A list->bool M f g t.
    (!a xs. c a /\ lh_apps t xs = prefix a /\ ~(D a = {}) ==> (ALL f xs <=> ALL g xs))
    ==> (lh_test_arg c prefix D M f 0 t <=> lh_test_arg c prefix D M g 0 t)`,
  REWRITE_TAC[LH_TEST_ARG; LH_WEAKEN_ZERO] THEN MESON_TAC[]);;

let LH_GOOD_EXISTS = prove
 (`!k:num->A->bool E c prefix D M.
    oc_sizes k /\ lh_catalogue k E c prefix D ==> ?g. lh_good_args c prefix D M g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`TC (lh_mem (k:num->A->bool))`;`E:lh_term->A`] WF_MEASURE_GEN) THEN
  ASM_SIMP_TAC[LH_TC_WF] THEN DISCH_THEN(fun wf ->
    MP_TAC(ISPEC `\g t. lh_test_arg c prefix (D:num->A list->bool) M g 0 t`
      (MATCH_MP WF_REC wf))) THEN
  BETA_TAC THEN REWRITE_TAC[LH_GOOD_ARGS] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_TEST_CONG THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_COMPLETION_AGREE THEN
  MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`E:lh_term->A`;`c:num->bool`;
     `prefix:num->lh_term`;`D:num->A list->bool`;`t:lh_term`;`a:num`] THEN
  ASM_REWRITE_TAC[]);;

let LH_TEST_WEAKEN = prove
 (`!n t c prefix D:num->A list->bool M g.
    lh_test_arg c prefix D M g n (lh_weaken n t) <=>
    lh_test_arg c prefix D M g 0 t`,
  REWRITE_TAC[LH_TEST_ARG; LH_UNDER_WEAKEN; LH_WEAKEN_EQ; LH_WEAKEN_ZERO]);;

let LH_TEST_AT = prove
 (`!c prefix D:num->A list->bool M g n t.
    lh_good_args c prefix D M g ==>
    (lh_test_arg c prefix D M g n (lh_weaken n t) <=> g t)`,
  REWRITE_TAC[LH_GOOD_ARGS; LH_TEST_WEAKEN] THEN MESON_TAC[]);;

let LH_TEST_ROOT = prove
 (`!c prefix D:num->A list->bool M g n t a.
    lh_test_arg c prefix D M g n t /\ c a /\ lh_under n t (prefix a) ==> M a`,
  SIMP_TAC[LH_TEST_ARG]);;

let LH_TEST_FEED = prove
 (`!c prefix D:num->A list->bool M g n f x a u v xs.
    lh_good_args c prefix D M g /\ (!j. c j /\ D j = {} ==> M j) /\
    lh_test_arg c prefix D M g n f /\ lh_test_arg c prefix D M g n x /\
    c a /\ f = lh_weaken n u /\ x = lh_weaken n v /\
    lh_apps (lh_apply u v) xs = prefix a /\ ALL g xs ==> M a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(D:num->A list->bool) a = {}` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:lh_term->bool) v` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_TEST_AT]; ALL_TAC] THEN
  UNDISCH_TAC `lh_test_arg c prefix (D:num->A list->bool) M g n f` THEN
  REWRITE_TAC[LH_TEST_ARG] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPECL [`a:num`;`u:lh_term`;`CONS v xs:lh_term list`]) THEN
  ASM_REWRITE_TAC[ALL; LH_APPS]);;

let LH_TEST_APP = prove
 (`!c prefix D:num->A list->bool M g n f x.
    lh_good_args c prefix D M g /\ (!j. c j /\ D j = {} ==> M j) /\
    lh_test_arg c prefix D M g n f /\ lh_test_arg c prefix D M g n x
    ==> lh_test_arg c prefix D M g n (lh_apply f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_TEST_ARG; LH_UNDER; LH_WEAKEN_APPLICATION] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`c:num->bool`;`prefix:num->lh_term`;`D:num->A list->bool`;
      `M:num->bool`;`g:lh_term->bool`;`n:num`;`f:lh_term`;`x:lh_term`;`a:num`;
      `a':lh_term`;`b:lh_term`;`[]:lh_term list`] LH_TEST_FEED) THEN
    ASM_REWRITE_TAC[LH_APPS; ALL] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[LH_TEST_ROOT]; ASM_MESON_TAC[LH_TEST_ROOT];
    MATCH_MP_TAC LH_TEST_FEED THEN
    MAP_EVERY EXISTS_TAC [`c:num->bool`;`prefix:num->lh_term`;`D:num->A list->bool`;
      `g:lh_term->bool`;`n:num`;`f:lh_term`;`x:lh_term`;`a':lh_term`;`b:lh_term`;
      `xs:lh_term list`] THEN ASM_MESON_TAC[]]);;
