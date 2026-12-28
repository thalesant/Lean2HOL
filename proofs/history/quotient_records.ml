(* The eliminator and constructor may carry different marks on the
   carrier and relation. Only the representative survives. *)
let LH_Q_SPLIT_RECORDS = prove
 (`!k:num->A->bool w r d N J G h e j u a rel x f y a1 rel1.
    (!i. lh_admissible N (d i) (h i)) /\
    G (lh_global (lh_id_of e lh_r_mk) [lh_leval r u]) = lh_q_bank N j 0 /\
    lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e lh_r_mk) [u]) [a;rel;x] /\
    ((?p g. f = lh_call (lh_id_of e lh_r_qind) [u] [a1;rel1;p;g] /\
           G (lh_global (lh_id_of e lh_r_qind) [lh_leval r u]) = lh_q_bank N j 1 /\
           lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e lh_r_qind) [u]) [a1;rel1;p;g] /\ y = lh_apply g x) \/
     (?v b l z. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a1;rel1;b;l;z] /\
           G (lh_global (lh_id_of e lh_r_qlift) [lh_leval r u;lh_leval r v]) = lh_q_bank N j 2 /\
           lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e lh_r_qlift) [u;v]) [a1;rel1;b;l;z] /\ y = lh_apply l x))
    ==> lh_quot_table (lh_eval k w r d) (lh_notes k w r N J G d h)
         (lh_apply f (lh_call (lh_id_of e lh_r_mk) [u] [a;rel;x])) y`,
  let clear = prove(`!N:A->bool x p. ~N x ==> lh_admissible N x p`,
    SIMP_TAC[LH_ADMISSIBLE]) in
  let small = map (fun i -> num_CONV(mk_small_numeral i)) (1--6) in
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_QUOT_TABLE] THEN STRIP_TAC THEN
  (MAP_EVERY EXISTS_TAC [`j:num`;`f:lh_term`;`lh_call (lh_id_of e lh_r_mk) [u] [a;rel;x]`]) THENL
   [MAP_EVERY EXISTS_TAC [`g:lh_term`;`x:lh_term`];
    MAP_EVERY EXISTS_TAC [`l:lh_term`;`x:lh_term`]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CLEAR]) THEN
  ASM_REWRITE_TAC[LH_CALL; LH_APPS; LH_NOTES; LH_MASK; MAP] THEN
  ASM_SIMP_TAC([LH_Q_BANK; LH_Q_CALL; clear; LH_NOTES_ADMISSIBLE; CONJUNCT1 LH_CURRY_NOTES;
    LH_Q_ROW; LH_PUSH; HD; NOT_SUC; SUC_INJ] @ small));;

let LH_PAINTED_QUOTIENT = prove
 (`!k:num->A->bool w old e r d N J G h base P g n j u a rel x f m v.
    let z = lh_call (lh_id_of e lh_r_mk) [u] [a;rel;x] in
    lh_active_names old e /\ lh_qmajor e f /\ lh_inert_cuts old P /\ lh_moving old f /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\
    lh_q_context N (lh_eval k w r d) G e r j u a rel x f /\ lh_painted P g n (lh_apply f z) v /\
    ((?b. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;b;m]) \/
     (?v b h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;m;h]))
    ==> ?v1. lh_painted P g n (lh_apply m x) v1 /\
             lh_quot_table (lh_eval k w r d) (lh_notes k w r N J G d h) v v1`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun a -> FIRST_ASSUM
    (X_CHOOSE_THEN `t:lh_term` (X_CHOOSE_THEN `t':lh_term` STRIP_ASSUME_TAC) o
     MATCH_MP LH_MOVING_PAINT o CONJ th o CONJ a))) THEN
  MP_TAC(INST [`t':lh_term`,`t:lh_term`] (SPEC_ALL LH_PAINTED_Q_MAJOR)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPEC_ALL LH_PAINTED_Q_METHOD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `a2:lh_term` (X_CHOOSE_THEN `rel2:lh_term`
      (X_CHOOSE_THEN `m1:lh_term` (CONJUNCTS_THEN ASSUME_TAC))))] THEN
  EXISTS_TAC `lh_apply m1 x1` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [LH_PAINTED] THEN DISJ2_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_Q_SPLIT_RECORDS THEN
  MAP_EVERY EXISTS_TAC [`j:num`;`a2:lh_term`;`rel2:lh_term`] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_Q_CONTEXT]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`b:lh_term`;`m1:lh_term`];
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`v':lh_level`;`b:lh_term`;`m1:lh_term`;`h':lh_term`]] THEN
  ASM_REWRITE_TAC[]);;
