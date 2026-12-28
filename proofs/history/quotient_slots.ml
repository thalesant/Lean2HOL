(* A quotient record retains only the representative. The two
   occurrences of the carrier and relation need not share notes. *)
let LH_Q_BUILD_SLOT = prove
 (`!N:A->bool j a r x sa sr sx.
    lh_admissible N a sa /\ lh_admissible N r sr /\ lh_admissible N x sx
    ==> lh_asks [a;r;x] [sa;sr;sx] (lh_q_bank N j 0) =
        lh_build_notes j [x] (IMAGE (\t. 0,t) sx)`,
  let small = map (fun i -> num_CONV(mk_small_numeral i)) (1--6) in
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC([LH_ASKS; HD; TL; LH_Q_BANK; LH_Q_CALL; CONJUNCT1 LH_CURRY_NOTES;
    LH_Q_ROW; LH_PUSH; NOT_SUC; SUC_INJ] @ small));;

let LH_HISTORY_Q_RESPONSES = prove
 (`!N:A->bool j a r x z out b f h sa sr sx ta tr tb tf th.
    let major = lh_mask N z (lh_asks [a;r;x] [sa;sr;sx] (lh_q_bank N j 0)) in
    ~N z /\ lh_admissible N a sa /\ lh_admissible N r sr /\ lh_admissible N x sx /\
    lh_admissible N a ta /\ lh_admissible N r tr /\
    lh_admissible N b tb /\ lh_admissible N f tf ==>
    lh_mask N out (lh_asks [a;r;b;f;z] [ta;tr;tb;tf;major] (lh_q_bank N j 1)) =
      lh_mask N out (lh_ask tf x sx) /\
    (lh_admissible N h th ==>
     lh_mask N out (lh_asks [a;r;b;f;h;z] [ta;tr;tb;tf;th;major] (lh_q_bank N j 2)) =
      lh_mask N out (lh_ask tf x sx))`,
  let clear = prove(`!N:A->bool x p. ~N x ==> lh_admissible N x p`,
    SIMP_TAC[LH_ADMISSIBLE]) in
  let small = map (fun i -> num_CONV(mk_small_numeral i)) (1--6) in
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_Q_BUILD_SLOT; LH_MASK] THEN CONJ_TAC THENL [ALL_TAC; DISCH_TAC] THEN
  ASM_SIMP_TAC([LH_ASKS; HD; TL; LH_Q_BANK; LH_Q_CALL; clear; CONJUNCT1 LH_CURRY_NOTES;
    LH_Q_ROW; LH_PUSH; NOT_SUC; SUC_INJ; LH_QUOTIENT_ROW] @ small));;

(* A quotient instruction sends pure inputs to pure results, even on
   arguments outside its typing domain. *)
let LH_Q_BANK_PURE = prove
 (`!N:A->bool j slot. lh_pure (lh_q_bank N j slot)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_Q_BANK] THEN
  MATCH_MP_TAC LH_CURRY_NOTES_CLEAN THEN REWRITE_TAC[LH_PURE_EMPTY] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_Q_ROW] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC LH_CLEAN_BUILD THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_PURE]) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC LH_CLEAN_READ THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_CLEAN_ASK THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LH_PURE; LH_SLICE; IN_ELIM_THM] THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0,t:A lh_note`) THEN ASM_REWRITE_TAC[]]);;
