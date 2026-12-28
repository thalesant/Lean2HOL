let LH_PAINTED_Q_METHOD = prove
 (`!k:num->A->bool w old e r d N G base P g n j u a rel x f t m.
    lh_moving old f /\ lh_inert_cuts old P /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    lh_q_context N (lh_eval k w r d) G e r j u a rel x f /\ lh_painted P g n f t /\
    ((?b. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;b;m]) \/
     (?v b h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;m;h]))
    ==> ?a1 rel1 m1. lh_painted P g n m m1 /\
       ((?b. t = lh_call (lh_id_of e lh_r_qind) [u] [a1;rel1;b;m1] /\
         G (lh_global (lh_id_of e lh_r_qind) [lh_leval r u]) = lh_q_bank N j 1 /\
         lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e lh_r_qind) [u]) [a1;rel1;b;m1]) \/
        (?v b h. t = lh_call (lh_id_of e lh_r_qlift) [u;v] [a1;rel1;b;m1;h] /\
         G (lh_global (lh_id_of e lh_r_qlift) [lh_leval r u;lh_leval r v]) = lh_q_bank N j 2 /\
         lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e lh_r_qlift) [u;v]) [a1;rel1;b;m1;h]))`,
  let call op us xs = MP_TAC(INST [op,`c:num`;us,`us:lh_level list`;xs,`xs:lh_term list`]
     (SPEC_ALL LH_PAINTED_Q_CALL)) in
  REWRITE_TAC[LH_Q_CONTEXT] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`b:lh_term`;`m:lh_term`]);
    FIRST_ASSUM(MP_TAC o SPECL [`v:lh_level`;`b:lh_term`;`m:lh_term`;`h:lh_term`])] THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `f:lh_term`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_MOVING_CALL]) THENL
   [call `lh_id_of e lh_r_qind` `[u:lh_level]` `[a;rel;b;m]:lh_term list`;
    call `lh_id_of e lh_r_qlift` `[u;v]:lh_level list` `[a;rel;b;m;h]:lh_term list`] THEN
  (ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[LH_PAINTED_ARGS] THEN STRIP_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:lh_term list`))) THEN
  MAP_EVERY EXISTS_TAC [`y:lh_term`;`y':lh_term`;`y''':lh_term`] THEN
  (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THENL
   [DISJ1_TAC THEN EXISTS_TAC `y'':lh_term`;
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`v:lh_level`;`y'':lh_term`;`y'''':lh_term`]] THEN
  ASM_REWRITE_TAC[]);;
