(* The major is slot zero. The method is one slot back for induction,
   two for lift because the proof of respectfulness comes in between. *)
let LH_Q_ROW = new_definition
 `lh_q_row j slot (xs:A list) (p:num->A lh_note->bool) =
    if slot = 0 then lh_build_notes j [HD xs] (IMAGE (\t. 0,t) (p 0))
    else lh_read_notes j (p 0) (\ys s. lh_ask (p slot) (HD ys) (lh_slice s 0))`;;

let LH_Q_FLOW = prove
 (`!j slot xs:A list p:(X->bool)->num->A lh_note->bool.
    (!i. lh_flow (\s. p s i)) ==> lh_flow (\s. lh_q_row j slot xs (p s))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_Q_ROW] THEN
  ASM_CASES_TAC `slot = 0` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC LH_FLOW_BUILD THEN REWRITE_TAC[LH_FLOW; IN_IMAGE] THEN
    GEN_TAC THEN MATCH_MP_TAC LH_NEED_EXISTS THEN GEN_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC LH_NEED_AND THEN RULE_ASSUM_TAC(REWRITE_RULE[LH_FLOW]) THEN
    ASM_REWRITE_TAC[LH_NEED_CONST];
    MATCH_MP_TAC LH_FLOW_READ THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC LH_FLOW_ASK THEN ASM_REWRITE_TAC[LH_FLOW_BASE]]);;

let LH_Q_CALL = prove
 (`!N:A->bool j slot xs p n x u. lh_admissible N x u ==>
    lh_ask (lh_curry_notes N (lh_q_row j slot) xs p (SUC n)) x u =
    lh_curry_notes N (lh_q_row j slot) (CONS x xs) (lh_push u p) n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[LH_CURRY_NOTES] THEN
  MATCH_MP_TAC (BETA_RULE (ISPECL [`N:A->bool`;`(:A)`;
    `\a v. lh_curry_notes (N:A->bool) (lh_q_row j slot)
        (CONS a xs) (lh_push v p) n`;`x:A`;`u:A lh_note->bool`] LH_ASK_TABULATE)) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN
  MATCH_MP_TAC LH_CURRY_NOTES_FLOW THEN BETA_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_Q_FLOW THEN ASM_REWRITE_TAC[];
    INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH; LH_FLOW_BASE]]);;

let LH_Q_BANK = new_definition
 `lh_q_bank (N:A->bool) j slot = lh_curry_notes N (lh_q_row j slot) [] (\i. {})
                                   (if slot = 0 then 3 else if slot = 1 then 5 else 6)`;;

(* Only the actual keys of a supplied call are constrained. *)
let LH_Q_CONTEXT = new_definition
 `lh_q_context (N:A->bool) (E:lh_term->A) G e r j u a rel x f <=>
    G (lh_global (lh_id_of e lh_r_mk) [lh_leval r u]) = lh_q_bank N j 0 /\
    lh_clear N E (lh_const_tm (lh_id_of e lh_r_mk) [u]) [a;rel;x] /\
    (!p g. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;p;g] ==>
        G (lh_global (lh_id_of e lh_r_qind) [lh_leval r u]) = lh_q_bank N j 1 /\
        lh_clear N E (lh_const_tm (lh_id_of e lh_r_qind) [u]) [a;rel;p;g]) /\
    (!v b l h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;h] ==>
        G (lh_global (lh_id_of e lh_r_qlift) [lh_leval r u;lh_leval r v]) = lh_q_bank N j 2 /\
        lh_clear N E (lh_const_tm (lh_id_of e lh_r_qlift) [u;v]) [a;rel;b;l;h])`;;

let LH_Q_RECORDS = prove
 (`!k:num->A->bool w r d N J G h e j u a rel x f y.
    (!i. lh_admissible N (d i) (h i)) /\
    lh_q_context N (lh_eval k w r d) G e r j u a rel x f /\
    ((?p g. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;p;g] /\ y = lh_apply g x) \/
     (?v b l z. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;z] /\ y = lh_apply l x))
    ==> lh_quot_table (lh_eval k w r d) (lh_notes k w r N J G d h)
         (lh_apply f (lh_call (lh_id_of e lh_r_mk) [u] [a;rel;x])) y`,
  let clear = prove(`!N:A->bool x p. ~N x ==> lh_admissible N x p`,
    SIMP_TAC[LH_ADMISSIBLE]) in
  let small = map (fun i -> num_CONV(mk_small_numeral i)) (1--6) in
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_Q_CONTEXT; LH_QUOT_TABLE] THEN STRIP_TAC THEN
  (MAP_EVERY EXISTS_TAC [`j:num`;`f:lh_term`;`lh_call (lh_id_of e lh_r_mk) [u] [a;rel;x]`]) THENL
   [MAP_EVERY EXISTS_TAC [`g:lh_term`;`x:lh_term`] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:lh_term`;`g:lh_term`]);
    MAP_EVERY EXISTS_TAC [`l:lh_term`;`x:lh_term`] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:lh_level`;`b:lh_term`;`l:lh_term`;`z:lh_term`])] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CLEAR]) THEN
  ASM_REWRITE_TAC[LH_CALL; LH_APPS; LH_NOTES; LH_MASK; MAP] THEN
  ASM_SIMP_TAC([LH_Q_BANK; LH_Q_CALL; clear; LH_NOTES_ADMISSIBLE; CONJUNCT1 LH_CURRY_NOTES;
    LH_Q_ROW; LH_PUSH; HD; NOT_SUC; SUC_INJ] @ small));;
