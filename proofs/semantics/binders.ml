(* Semantic rules for the fixed part of the calculus. The body
   hypotheses quantify over all fitting assignments, even when the
   outer context has only one such assignment. *)
let LH_AT_SORT = prove
 (`!k:num->A->bool w r g a b u d.
     oc_sizes k /\ lh_holds k w r g a b (lh_sort_tm u) /\ lh_fits k w r g d
     ==> lh_eval k w r d a = lh_eval k w r d b /\
         lh_eval k w r d a IN lh_class k (lh_leval r u)`,
  REWRITE_TAC[LH_HOLDS; LH_SAT; LH_EVAL] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_EL_POINTS]);;

let LH_BINDER_VALUES = prove
 (`!k:num->A->bool w r g a b c t d.
     lh_holds k w r (lh_ext g a) b c t /\ lh_fits k w r g d ==>
     (!x. x IN lh_el k (lh_eval k w r d a) ==>
        lh_eval k w r (lh_push x d) b = lh_eval k w r (lh_push x d) c) /\
     lh_section k (lh_eval k w r d a)
       (\x. lh_eval k w r (lh_push x d) t) (\x. lh_eval k w r (lh_push x d) b)`,
  REWRITE_TAC[LH_HOLDS; LH_SAT; LH_SECTION] THEN
  MESON_TAC[LH_FITS_EXT]);;

let LH_BINDER_TYPES = prove
 (`!k:num->A->bool w r g a a' b b' u v d.
    oc_sizes k /\ lh_holds k w r g a a' (lh_sort_tm u) /\
    lh_holds k w r (lh_ext g a) b b' (lh_sort_tm v) /\ lh_fits k w r g d
    ==> lh_eval k w r d a = lh_eval k w r d a' /\
        (!x. x IN lh_el k (lh_eval k w r d a) ==>
           lh_eval k w r (lh_push x d) b = lh_eval k w r (lh_push x d) b') /\
        lh_typed k (lh_leval r u) (lh_leval r v) (lh_eval k w r d a)
           (\x. lh_eval k w r (lh_push x d) b)`,
  REWRITE_TAC[LH_TYPED] THEN MESON_TAC[LH_AT_SORT; LH_FITS_EXT]);;

let LH_HOLDS_PI = prove
 (`!k:num->A->bool w r g a a' b b' u v.
    oc_sizes k /\ lh_holds k w r g a a' (lh_sort_tm u) /\
    lh_holds k w r (lh_ext g a) b b' (lh_sort_tm v)
    ==> lh_holds k w r g (lh_pi_tm a b) (lh_pi_tm a' b')
                         (lh_sort_tm (lh_imax_expr u v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [LH_HOLDS] THEN X_GEN_TAC `d:num->A` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `g:lh_entry list`;`a:lh_term`;`a':lh_term`;`b:lh_term`;`b':lh_term`;
    `u:lh_level`;`v:lh_level`;`d:num->A`] LH_BINDER_TYPES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[LH_SAT; LH_EVAL; LH_LEVAL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_PI_CONG THEN BETA_TAC THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[LH_EL_POINTS; LH_PI_FORM]]);;

let LH_HOLDS_LAM = prove
 (`!k:num->A->bool w r g a a' b x y u v.
    oc_sizes k /\ lh_holds k w r g a a' (lh_sort_tm u) /\
    lh_holds k w r (lh_ext g a) b b (lh_sort_tm v) /\
    lh_holds k w r (lh_ext g a) x y b
    ==> lh_holds k w r g (lh_lam_tm a x) (lh_lam_tm a' y) (lh_pi_tm a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_HOLDS; LH_SAT; LH_EVAL] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC LH_LAM_CONG THEN BETA_TAC THEN
    ASM_MESON_TAC[LH_BINDER_VALUES; LH_AT_SORT];
    MATCH_MP_TAC LH_LAM_IN THEN
    MAP_EVERY EXISTS_TAC [`lh_leval r u`;`lh_leval r v`] THEN
    ASM_MESON_TAC[LH_BINDER_TYPES; LH_BINDER_VALUES]]);;

let LH_AT_VALUE = prove
 (`!k:num->A->bool w r g a x y d.
     lh_holds k w r g x y a /\ lh_fits k w r g d
     ==> lh_eval k w r d x = lh_eval k w r d y /\
         lh_eval k w r d x IN lh_el k (lh_eval k w r d a)`,
  SIMP_TAC[LH_HOLDS; LH_SAT]);;

let LH_AT_FUNCTION = prove
 (`!k:num->A->bool w r g a b x y d.
     lh_holds k w r g x y (lh_pi_tm a b) /\ lh_fits k w r g d
     ==> lh_eval k w r d x = lh_eval k w r d y /\
         lh_eval k w r d x IN lh_el k
          (lh_pi k (lh_eval k w r d a) (\z. lh_eval k w r (lh_push z d) b))`,
  SIMP_TAC[LH_HOLDS; LH_SAT; LH_EVAL]);;

let LH_HOLDS_APP = prove
 (`!k:num->A->bool w r g a b f h x y u v.
    oc_sizes k /\ lh_holds k w r g a a (lh_sort_tm u) /\
    lh_holds k w r (lh_ext g a) b b (lh_sort_tm v) /\
    lh_holds k w r g f h (lh_pi_tm a b) /\ lh_holds k w r g x y a
    ==> lh_holds k w r g (lh_apply f x) (lh_apply h y) (lh_plug x b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_HOLDS; LH_SAT; LH_EVAL; LH_EVAL_PLUG] THEN
  X_GEN_TAC `d:num->A` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_APP_CONG; LH_AT_VALUE];
    MP_TAC(ISPECL [`k:num->A->bool`;`lh_leval r u`;`lh_leval r v`;
      `lh_eval (k:num->A->bool) w r d a`;
      `\z. lh_eval (k:num->A->bool) w r (lh_push z d) b`;
      `lh_eval (k:num->A->bool) w r d f`;`lh_eval (k:num->A->bool) w r d x`] LH_APP_IN) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[LH_BINDER_TYPES; LH_AT_FUNCTION; LH_AT_VALUE]]);;

let LH_HOLDS_BETA = prove
 (`!k:num->A->bool w r g a b f x u v.
    oc_sizes k /\ lh_holds k w r g a a (lh_sort_tm u) /\
    lh_holds k w r (lh_ext g a) b b (lh_sort_tm v) /\
    lh_holds k w r (lh_ext g a) f f b /\ lh_holds k w r g x x a
    ==> lh_holds k w r g (lh_apply (lh_lam_tm a f) x) (lh_plug x f) (lh_plug x b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_HOLDS; LH_SAT; LH_EVAL; LH_EVAL_PLUG] THEN
  X_GEN_TAC `d:num->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `lh_app k (lh_lam k (lh_eval (k:num->A->bool) w r d a)
       (\z. lh_eval k w r (lh_push z d) f)) (lh_eval k w r d x) =
     lh_eval k w r (lh_push (lh_eval k w r d x) d) f`
    (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`lh_leval r u`;`lh_leval r v`;
       `lh_eval (k:num->A->bool) w r d a`;
       `\z. lh_eval (k:num->A->bool) w r (lh_push z d) b`;
       `\z. lh_eval (k:num->A->bool) w r (lh_push z d) f`] LH_BETA) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[LH_BINDER_TYPES; LH_BINDER_VALUES];
       DISCH_THEN(MP_TAC o SPEC `lh_eval (k:num->A->bool) w r d x`) THEN
       BETA_TAC THEN ASM_MESON_TAC[LH_AT_VALUE]];
    ASM_MESON_TAC[LH_FITS_EXT; LH_AT_VALUE]]);;

let LH_HOLDS_ETA = prove
 (`!k:num->A->bool w r g a b f u v.
    oc_sizes k /\ lh_holds k w r g a a (lh_sort_tm u) /\
    lh_holds k w r (lh_ext g a) b b (lh_sort_tm v) /\
    lh_holds k w r g f f (lh_pi_tm a b)
    ==> lh_holds k w r g f (lh_lam_tm a (lh_apply (lh_weaken 1 f) (lh_var 0)))
                          (lh_pi_tm a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_HOLDS; LH_SAT; LH_EVAL; LH_EVAL_WEAKEN; LH_PUSH; ETA_AX] THEN
  X_GEN_TAC `d:num->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_leval r u`;`lh_leval r v`;
    `lh_eval (k:num->A->bool) w r d a`;
    `\z. lh_eval (k:num->A->bool) w r (lh_push z d) b`;
    `lh_eval (k:num->A->bool) w r d f`] LH_ETA) THEN
  ASM_MESON_TAC[LH_BINDER_TYPES; LH_AT_FUNCTION]);;

let LH_HOLDS_LET = prove
 (`!k:num->A->bool w r g a v b t.
    lh_holds k w r g v v a /\ lh_holds k w r (APPEND g [lh_define a v]) b b t
    ==> lh_holds k w r g (lh_let a v b) (lh_plug v b) (lh_plug v t) /\
        lh_holds k w r g (lh_let a v b) (lh_let a v b) (lh_plug v t)`,
  REWRITE_TAC[LH_HOLDS; LH_SAT; LH_EVAL; LH_EVAL_PLUG] THEN
  MESON_TAC[LH_FITS_DEF]);;

let LH_PROOF_UNIQUE = prove
 (`!k:num->A->bool a x y.
    oc_sizes k /\ a IN lh_class k 0 /\ x IN lh_el k a /\ y IN lh_el k a ==> x = y`,
  REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[LH_EL_POINTS; IN_SING; NOT_IN_EMPTY] THEN MESON_TAC[]);;

let LH_HOLDS_IRREL = prove
 (`!k:num->A->bool w r g t x y.
    oc_sizes k /\ lh_holds k w r g t t (lh_sort_tm lh_zero) /\
    lh_holds k w r g x x t /\ lh_holds k w r g y y t
    ==> lh_holds k w r g x y t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_HOLDS; LH_SAT] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC LH_PROOF_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`lh_eval (k:num->A->bool) w r d t`] THEN
    ASM_MESON_TAC[LH_AT_SORT; LH_LEVAL; LH_AT_VALUE];
    ASM_MESON_TAC[LH_AT_VALUE]]);;
