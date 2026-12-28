let LH_PAINTED_CLEAR = prove
 (`!xs ys k:num->A->bool w r d N f u P g n base.
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    lh_eval k w r d u = lh_eval k w r d f /\ ALL2 (lh_painted P g n) xs ys /\
    lh_clear N (lh_eval k w r d) f xs ==> lh_clear N (lh_eval k w r d) u ys`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2; LH_CLEAR] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_ASSUM(MATCH_MP_TAC o SPEC `t':lh_term list`) THEN
  MAP_EVERY EXISTS_TAC [`lh_apply f h`;`P:lh_term->bool`;`g:num`;`n:num`;`base:num->A`] THEN
  ASM_REWRITE_TAC[LH_EVAL] THEN ASM_MESON_TAC[LH_PAINT_VALUE]);;

let LH_PAINTED_ARGS = prove
 (`(!ys P g n. ALL2 (lh_painted P g n) [] ys <=> ys = []) /\
    (!ys P g n x xs. ALL2 (lh_painted P g n) (CONS x xs) ys <=>
       ?y zs. ys = CONS y zs /\ lh_painted P g n x y /\ ALL2 (lh_painted P g n) xs zs)`,
  CONJ_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL2; NOT_CONS_NIL; CONS_11] THEN MESON_TAC[]);;

let LH_PAINTED_Q_CALL = prove
 (`!k:num->A->bool w old r d N base P g n c us xs t.
    lh_inert_cuts old P /\ lh_named old c /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    lh_clear N (lh_eval k w r d) (lh_const_tm c us) xs /\
    lh_painted P g n (lh_call c us xs) t
    ==> ?ys. t = lh_call c us ys /\ lh_clear N (lh_eval k w r d) (lh_const_tm c us) ys /\
              ALL2 (lh_painted P g n) xs ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`old:lh_item list`,`e:lh_item list`] (SPEC_ALL LH_PAINTED_CALL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ys:lh_term list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ys:lh_term list` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LH_PAINTED_CLEAR THEN MAP_EVERY EXISTS_TAC [`xs:lh_term list`;`lh_const_tm c us`;
     `P:lh_term->bool`;`g:num`;`n:num`;`base:num->A`] THEN ASM_REWRITE_TAC[]);;

let LH_PAINTED_Q_MAJOR = prove
 (`!k:num->A->bool w old e r d N G base P g n j u a rel x f t.
    lh_active_names old e /\ lh_qmajor e f /\ lh_inert_cuts old P /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    lh_q_context N (lh_eval k w r d) G e r j u a rel x f /\
    lh_painted P g n (lh_call (lh_id_of e lh_r_mk) [u] [a;rel;x]) t
    ==> ?a1 rel1 x1. t = lh_call (lh_id_of e lh_r_mk) [u] [a1;rel1;x1] /\
         lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e lh_r_mk) [u]) [a1;rel1;x1] /\
         lh_painted P g n x x1`,
  REWRITE_TAC[LH_Q_CONTEXT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`lh_id_of e lh_r_mk`,`c:num`;`[u:lh_level]`,`us:lh_level list`;
    `[a;rel;x]:lh_term list`,`xs:lh_term list`] (SPEC_ALL LH_PAINTED_Q_CALL)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_MESON_TAC[LH_ACTIVE_NAMES; LH_QMAJOR; LH_PRESENT; ALL];
    REWRITE_TAC[LH_PAINTED_ARGS] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var(lhs(concl th)) && type_of(lhs(concl th)) = `:lh_term list`))) THEN
    MAP_EVERY EXISTS_TAC [`y:lh_term`;`y':lh_term`;`y'':lh_term`] THEN ASM_REWRITE_TAC[]]);;
