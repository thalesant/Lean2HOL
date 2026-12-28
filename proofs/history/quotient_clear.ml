(* Use only the declarations and grants that a typed call requests. *)
let LH_TYPED_PREFIX_VALUES = prove
 (`!k:num->A->bool w e m r cap p g d f us xs t.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_prefix e m r cap p g f us xs t
    ==> lh_supplied_prefix k w e m r cap d f us xs t`,
  REWRITE_TAC[LH_REALIZATION; LH_MEETS; LH_STABLE] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:lh_symbol->A list->A`) THEN
  REWRITE_TAC[LH_AGREES_REFL] THEN DISCH_THEN(CHOOSE_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC LH_PREFIX_VALUES THEN
  EXISTS_TAC `p:lh_goal->bool` THEN ASM_MESON_TAC[LH_PREMISES;
    REWRITE_RULE[SUBSET; IN] LH_DERIVATION_SOUND]);;

let LH_Q_MAJOR_CLEAR = prove
 (`!k:num->A->bool w e m r cap p g d N u a rel x q f.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!z. N z ==> ~(z = lh_star k) /\ lh_label k z = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_q_domains k w e m r cap /\ lh_qmajor e f /\
    lh_prefix e m r cap p g (lh_id_of e lh_r_mk) [u] [a;rel;x] q
    ==> lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e lh_r_mk) [u]) [a;rel;x]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`d:num->A`; `u:lh_level`; `a:lh_term`; `rel:lh_term`;
    `x:lh_term`; `q:lh_term`; `f:lh_term`] o
    REWRITE_RULE[LH_Q_DOMAINS; LET_DEF; LET_END_DEF] o GEN_REWRITE_RULE I [LH_Q_DOMAINS]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_TYPED_PREFIX_VALUES THEN
    MAP_EVERY EXISTS_TAC [`p:lh_goal->bool`; `g:lh_entry list`] THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX]) THEN
  MP_TAC(ISPECL [`[a;rel;x]:lh_term list`; `k:num->A->bool`; `w:lh_symbol->A list->A`;
    `e:lh_item list`; `m:num`; `r:num->num`; `cap:num`; `g:lh_entry list`; `N:A->bool`;
    `d:num->A`; `p:lh_goal->bool`; `lh_const_tm (lh_id_of e lh_r_mk) [u]`;
    `a':lh_term`; `q:lh_term`] LH_CLEAR_SPINE_IFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[LH_APPS; LH_EVAL; MAP; REWRITE_RULE[LH_TWICE] LH_MK_AT] THEN
  MATCH_MP_TAC LH_MK_UNMASKED THEN ASM_REWRITE_TAC[]);;
