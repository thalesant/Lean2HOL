(* A catalogue and public assignment are chosen afresh at X. The
   earlier rules may depend on X. No variance condition is imposed. *)
let LH_COPY_DATA = new_definition
 `lh_copy_data (k:num->A->bool) sys c X P <=>
   ?D E prefix rank. lh_catalogue k E c prefix D /\
     (!q. q IN P ==> c (FST q) /\ SND q IN D (FST q)) /\
     lh_prior_blocks sys c D X P prefix rank`;;

let LH_PUBLIC_LEAST = prove
 (`!k:num->A->bool sys c X P.
    oc_sizes k /\ lh_copy_data k sys c X P ==>
    P SUBSET lh_lfp (lh_pred_g sys c X)`,
  REWRITE_TAC[LH_COPY_DATA] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`E:lh_term->A`;`c:num->bool`;
    `prefix:num->lh_term`;`D:num->A list->bool`;
    `lh_member_good D P (lh_lfp (lh_pred_g (sys:(num,A,A list,A)lh_system) c X))`]
    LH_GOOD_EXISTS) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g:lh_term->bool`) THEN
  SUBGOAL_THEN `!t. (g:lh_term->bool) t` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_ARG_ANY THEN MAP_EVERY EXISTS_TAC
     [`k:num->A->bool`;`E:lh_term->A`;`c:num->bool`;`prefix:num->lh_term`;
      `D:num->A list->bool`;
      `lh_member_good D P (lh_lfp (lh_pred_g (sys:(num,A,A list,A)lh_system) c X))`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MESON_TAC[LH_MEMBER_EMPTY]; ALL_TAC] THEN
    MATCH_MP_TAC LH_DECLARATIONS_GOOD THEN MAP_EVERY EXISTS_TAC
     [`k:num->A->bool`;`E:lh_term->A`;`sys:(num,A,A list,A)lh_system`;
      `c:num->bool`;`D:num->A list->bool`;`X:num#A list->bool`;`P:num#A list->bool`;
      `prefix:num->lh_term`;`rank:num->num`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`a:num`;`js:A list`] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `a:num,js:A list`) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_member_good D P (lh_lfp (lh_pred_g (sys:(num,A,A list,A)lh_system) c X)) a`
    MP_TAC THENL
   [MATCH_MP_TAC LH_TEST_ROOT THEN MAP_EVERY EXISTS_TAC
     [`c:num->bool`;`prefix:num->lh_term`;`D:num->A list->bool`;`g:lh_term->bool`;
      `0`;`(prefix:num->lh_term) a`] THEN
    ASM_REWRITE_TAC[LH_UNDER_ROOT] THEN ASM_MESON_TAC[LH_GOOD_ARGS];
    REWRITE_TAC[LH_MEMBER_GOOD] THEN ASM_MESON_TAC[]]);;

let LH_PREDICATE_COMPARISON = prove
 (`!k:num->A->bool sys c X P.
    oc_sizes k /\ lh_public_closed sys c X P /\ lh_copy_data k sys c X P
    ==> P = lh_lfp (lh_pred_g sys c X)`,
  MESON_TAC[LH_LEAST_PUBLIC; LH_PUBLIC_LEAST; SUBSET_ANTISYM]);;

(* Return to the joint system only after obtaining the equality for
   every X. H is the public operator on the originals. *)
let LH_PUBLIC_BEKIC = prove
 (`!sys:(num,A,A list,A)lh_system c P H.
    (!X. P X = lh_lfp (lh_pred_g sys c X)) /\
    (!X. H X = lh_pred_f sys c X (P X)) ==>
    (!X Y. X SUBSET Y ==> P X SUBSET P Y) /\
    lh_generated sys DIFF lh_copy_mask c = lh_lfp H /\
    lh_generated sys INTER lh_copy_mask c = P (lh_lfp H) /\
    lh_generated sys = lh_mix c (lh_lfp H) (P (lh_lfp H))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC (MATCH_MP LH_INNER_PARAMETER
      (ISPECL [`sys:(num,A,A list,A)lh_system`;`c:num->bool`] LH_PRED_JOINT)); ALL_TAC] THEN
  SUBGOAL_THEN `lh_outer (lh_pred_f (sys:(num,A,A list,A)lh_system) c) (lh_pred_g sys c) = H`
    ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM; LH_OUTER] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`sys:(num,A,A list,A)lh_system`;`c:num->bool`] LH_PRED_LEAST) THEN
  REWRITE_TAC[MATCH_MP LH_BEKIC_EQ
    (ISPECL [`sys:(num,A,A list,A)lh_system`;`c:num->bool`] LH_PRED_JOINT)] THEN
  ASM_REWRITE_TAC[LH_MIX] THEN SET_TAC[]);;

let LH_RESTORE_PREDICATES = prove
 (`!k:num->A->bool sys c P H.
    oc_sizes k /\
    (!X. lh_public_closed sys c X (P X) /\ lh_copy_data k sys c X (P X)) /\
    (!X. H X = lh_pred_f sys c X (P X))
    ==> (!X. P X = lh_lfp (lh_pred_g sys c X)) /\
        (!X Y. X SUBSET Y ==> P X SUBSET P Y) /\
        lh_generated sys DIFF lh_copy_mask c = lh_lfp H /\
        lh_generated sys INTER lh_copy_mask c = P (lh_lfp H) /\
        lh_generated sys = lh_mix c (lh_lfp H) (P (lh_lfp H))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (TAUT
    `(p ==> q) /\ p ==> p /\ q`) THEN CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC LH_PUBLIC_BEKIC THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN MATCH_MP_TAC LH_PREDICATE_COMPARISON THEN
    EXISTS_TAC `k:num->A->bool` THEN ASM_REWRITE_TAC[]]);;

let LH_RESTORED_INDUCTION = prove
 (`!sys:(num,A,A list,A)lh_system c X Y R.
    lh_generated sys = lh_mix c X Y /\
    (!w. lh_enabled sys w /\ lh_needs sys w (lh_mix c X Y) /\
        (!p. p IN lh_positions sys w ==> R (lh_input_at sys w p))
        ==> R (lh_out sys w))
    ==> !q. q IN lh_mix c X Y ==> R q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> SUBST1_TAC(SYM th)) THEN
  MATCH_MP_TAC LH_GENERATED_INDUCT THEN ASM_REWRITE_TAC[LH_APPLICABLE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_NEEDS]) THEN ASM_MESON_TAC[]);;
