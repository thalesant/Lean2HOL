(* Clearance follows from membership in a formed product, including
   the collapsed case. The last result of an application may be masked. *)
let LH_PRODUCT_UNMASKED = prove
 (`!k:num->A->bool i j a b z N.
    oc_sizes k /\ lh_typed k i j a b /\ z IN lh_el k (lh_pi k a b) /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7)
    ==> ~N z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`j:num`;`a:A`;`b:A->A`] LH_PI_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  ASM_MESON_TAC[LH_SECTION_UNMASKED]);;

let LH_SPINE_HEAD_UNMASKED = prove
 (`!k:num->A->bool w e m r cap g N d p f a b.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\
    lh_pi_prem r cap p g a b /\ lh_has p g f (lh_pi_tm a b)
    ==> ~N (lh_eval k w r d f)`,
  REWRITE_TAC[LH_PI_PREM; LH_FORM; LH_TYPE_EQ; LH_HAS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!g x y z. p (lh_eq g x y z) ==> lh_holds (k:num->A->bool) w r g x y z`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_RELATIVE THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC (ISPEC `k:num->A->bool` LH_PRODUCT_UNMASKED) THEN MAP_EVERY EXISTS_TAC
   [`lh_leval r u`;`lh_leval r u'`;`lh_eval (k:num->A->bool) w r d a`;
    `\x. lh_eval (k:num->A->bool) w r (lh_push x d) b`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_BINDER_TYPES];
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:lh_entry list`;`f:lh_term`;`f:lh_term`;`lh_pi_tm a b`]) THEN
    ASM_REWRITE_TAC[LH_HOLDS; LH_SAT] THEN DISCH_THEN(MP_TAC o SPEC `d:num->A`) THEN
    ASM_REWRITE_TAC[LH_EVAL]]);;

let LH_CLEAR_SPINE_IFF = prove
 (`!xs k:num->A->bool w e m r cap g N d p f a b.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_spine r cap p g f a xs b ==>
    (lh_clear N (lh_eval k w r d) f xs <=> ~N (lh_eval k w r d (lh_apps f xs)))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_SPINE; LH_CLEAR; LH_APPS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~N (lh_eval (k:num->A->bool) w r d f)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_SPINE_HEAD_UNMASKED THEN MAP_EVERY EXISTS_TAC
     [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;`p:lh_goal->bool`;
      `d':lh_term`;`t':lh_term`] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;
      `p:lh_goal->bool`;`lh_plug h t'`;`b:lh_term`] THEN ASM_REWRITE_TAC[]]);;

(* q is the raw observer at the head. At saturation exactly the final
   mask remains. This also handles an empty application list. *)
let LH_SPINE_ASKS = prove
 (`!xs k:num->A->bool w e m r cap g N J G d h p f a b q.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_spine r cap p g f a xs b /\
    R f = lh_mask N (E f) q ==>
    R (lh_apps f xs) = lh_mask N (E (lh_apps f xs)) (lh_asks (MAP E xs) (MAP R xs) q)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LH_SPINE; LH_APPS;
    LH_ASKS; MAP; HD; TL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~N (lh_eval (k:num->A->bool) w r d f)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_SPINE_HEAD_UNMASKED THEN MAP_EVERY EXISTS_TAC
     [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;`p:lh_goal->bool`;
      `d':lh_term`;`t':lh_term`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;
    `p:lh_goal->bool`;`lh_plug h t'`;`b:lh_term`] THEN
  ASM_REWRITE_TAC[LH_NOTES; LH_MASK]);;

let LH_PREFIX_ASKS = prove
 (`!k:num->A->bool w e m r cap g N J G d h p c us xs b.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_prefix e m r cap p g c us xs b ==>
    R (lh_call c us xs) = lh_mask N (E (lh_call c us xs))
      (lh_asks (MAP E xs) (MAP R xs) (G (lh_global c (MAP (lh_leval r) us))))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PREFIX; LH_CALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SPINE_ASKS) THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;
    `p:lh_goal->bool`;`a:lh_term`;`b:lh_term`] THEN ASM_REWRITE_TAC[LH_NOTES]);;
