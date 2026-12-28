(* Tag separation is available on valid sections. No condition is
   imposed on the result of evaluating an ill-typed lambda. *)
let LH_SECTION_UNMASKED = prove
 (`!k:num->A->bool i j a b f N.
    oc_sizes k /\ lh_typed k i j a b /\ lh_section k a b f /\
    (!z. N z ==> ~(z = lh_star k) /\ lh_label k z = 7)
    ==> ~N (lh_lam k a f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`j:num`;`a:A`;`b:A->A`;`f:A->A`]
    LH_SECTION_BOUND) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[LH_LAM] THEN COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  ASM_SIMP_TAC[LH_FN; LH_LABEL_TAG; ALL; ARITH]);;

let LH_BETA_UNMASKED = prove
 (`!k:num->A->bool w e m r cap g N d p a b t.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!z. N z ==> ~(z = lh_star k) /\ lh_label k z = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\
    lh_pi_prem r cap p g a t /\ p (lh_eq (lh_ext g a) b b t)
    ==> ~N (lh_eval k w r d (lh_lam_tm a b))`,
  REWRITE_TAC[LH_PI_PREM; LH_FORM; LH_TYPE_EQ; LH_EVAL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!g x y z. p (lh_eq g x y z) ==> lh_holds (k:num->A->bool) w r g x y z`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_RELATIVE THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LH_SECTION_UNMASKED THEN
  MAP_EVERY EXISTS_TAC [`lh_leval r u`;`lh_leval r u'`;
    `\x. lh_eval (k:num->A->bool) w r (lh_push x d) t`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_BINDER_TYPES]; ASM_MESON_TAC[LH_BINDER_VALUES]]);;
