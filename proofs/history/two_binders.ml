(* Keep formation, full application and abstraction together. *)
let LH_BIND_LAWS = prove
 (`!k:num->A->bool i j a b.
    oc_sizes k /\ a IN lh_class k i /\ (!x. x IN lh_el k a ==> b x IN lh_class k j)
    ==> lh_pi k a b IN lh_class k (lh_imax i j) /\
        (!z x. z IN lh_el k (lh_pi k a b) /\ x IN lh_el k a
               ==> lh_app k z x IN lh_el k (b x)) /\
        (!f. (!x. x IN lh_el k a ==> f x IN lh_el k (b x))
             ==> lh_lam k a f IN lh_el k (lh_pi k a b) /\
                 (!x. x IN lh_el k a ==> lh_app k (lh_lam k a f) x = f x))`,
  REWRITE_TAC[GSYM LH_SECTION] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM LH_TYPED] THEN
  MESON_TAC[LH_PI_FORM; LH_APP_IN; LH_LAM_IN; LH_BETA]);;

let LH_TWO_PI = new_definition
 `lh_two_pi (k:num->A->bool) B =
    lh_pi k (lh_sort k 0) (\a. lh_pi k (lh_sort k 0) (B a))`;;

let LH_TWO_LAM = new_definition
 `lh_two_lam (k:num->A->bool) f =
    lh_lam k (lh_sort k 0) (\a. lh_lam k (lh_sort k 0) (f a))`;;

let LH_TWO_BIND = prove
 (`!k:num->A->bool j B.
    oc_sizes k /\ 0 < j /\
    (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==> B a b IN lh_class k j)
    ==> lh_two_pi k B IN lh_class k j /\
        (!z a b. z IN lh_el k (lh_two_pi k B) /\
                 a IN lh_class k 0 /\ b IN lh_class k 0
             ==> lh_run_args k z [a;b] IN lh_el k (B a b)) /\
        (!f. (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==> f a b IN lh_el k (B a b))
             ==> lh_two_lam k f IN lh_el k (lh_two_pi k B) /\
                 (!a b. a IN lh_class k 0 /\ b IN lh_class k 0
                       ==> lh_run_args k (lh_two_lam k f) [a;b] = f a b))`,
  REWRITE_TAC[LH_TWO_PI; LH_TWO_LAM; LH_RUN_ARGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let rule = REWRITE_RULE[LH_IMAX] (ISPECL [`k:num->A->bool`;`SUC 0`;`j:num`;
    `lh_sort (k:num->A->bool) 0`] LH_BIND_LAWS) in
  let rule = SIMP_RULE[ASSUME `oc_sizes (k:num->A->bool)`; LH_EL_POINTS; LH_SORT_CLASS;
    ASSUME `0 < j`; ARITH_RULE `0 < j ==> ~(j = 0) /\ MAX (SUC 0) j = j`] rule in
  MP_TAC(SPEC `\a:A. lh_pi (k:num->A->bool) (lh_sort k 0) (B a)` rule) THEN
  SUBGOAL_THEN `!a:A. a IN lh_class (k:num->A->bool) 0 ==>
      lh_pi k (lh_sort k 0) (B a) IN lh_class k j` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC(SPEC `(B:A->A->A) a` rule) THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `(B:A->A->A) a` rule) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `f:A->A->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\a:A. lh_lam (k:num->A->bool) (lh_sort k 0) (f a)`) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MP_TAC(SPEC `(B:A->A->A) x` rule) THEN ASM_SIMP_TAC[];
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `(B:A->A->A) a` rule) THEN ASM_SIMP_TAC[]]]);;
