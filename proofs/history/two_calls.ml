(* Restricted observer for the single admitted block. No designation
   or earlier declaration is present. Other entries are empty. *)
let LH_TWO_STEP = new_definition
 `lh_two_step (k:num->A->bool) w r N J d G z =
    if z = lh_global 1 [] then
      lh_curry_notes N (lh_slot_build 1 0) [] (\i. {}) 2
    else if z = lh_global 2 [] then
      lh_curry_notes N
        (lh_slot_peer k w r N J d 2 (\j. j = 1)
           (\j. lh_row_body [] lh_two_views [2] 0) G) [] (\i. {}) 5
    else {}`;;

let LH_TWO_BANK = new_definition
 `lh_two_bank (k:num->A->bool) w r N J d =
    lh_bank (lh_tables (lh_simultaneous (lh_two_step k w r N J d)))`;;

let LH_TWO_BANK_LAWS = prove
 (`!k:num->A->bool w r N J d.
    let G = lh_two_bank k w r N J d in
    G = lh_two_step k w r N J d G /\ (!z. lh_pure (G z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; LH_TWO_BANK] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PEER_TABLES) THEN
  REWRITE_TAC[LH_TWO_STEP] THEN CONJ_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `z = lh_global 1 []` THEN ASM_REWRITE_TAC[LH_FLOW_BASE] THEN
    ASM_CASES_TAC `z = lh_global 2 []` THEN ASM_REWRITE_TAC[LH_FLOW_BASE] THEN
    MATCH_MP_TAC LH_CURRY_NOTES_FLOW THEN REWRITE_TAC[LH_FLOW_BASE; LH_SLOT_PEER] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_DISPATCH_FLOW THEN ASM_REWRITE_TAC[LH_BANK_FLOW];
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    TRY (MATCH_MP_TAC LH_CURRY_NOTES_CLEAN THEN
         CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[LH_PURE; NOT_IN_EMPTY]]) THEN
    REWRITE_TAC[LH_SLOT_PEER] THEN
    ASM_SIMP_TAC[LH_SLOT_BUILD_CLEAN; LH_DISPATCH_CLEAN;
                 prove(`lh_pure ({}:A lh_note->bool)`, REWRITE_TAC[LH_PURE; NOT_IN_EMPTY])]]);;

let LH_TWO_ENTRIES = prove
 (`!k:num->A->bool w r N J d.
    let G = lh_two_bank k w r N J d in
    G (lh_global 1 []) = lh_curry_notes N (lh_slot_build 1 0) [] (\i. {}) 2 /\
    G (lh_global 2 []) = lh_curry_notes N
        (lh_slot_peer k w r N J d 2 (\j. j = 1)
           (\j. lh_row_body [] lh_two_views [2] 0) G) [] (\i. {}) 5`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV)
    [CONJUNCT1(SPEC_ALL(REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TWO_BANK_LAWS))] THEN
  REWRITE_TAC[LH_TWO_STEP; LH_SYMBOL_INJ; ARITH]);;

let LH_TWO_BUILD_CALL = prove
 (`!k:num->A->bool w r J d a b s t.
    let G = lh_two_bank k w r (\x. F) J d in
    lh_asks [a;b] [s;t] (G (lh_global 1 [])) =
      lh_build_notes 1 [a;b] (lh_slot_vector [s;t])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF;
    REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_ENTRIES] THEN
  MP_TAC(ISPECL [`(\x:A. F)`;`1`;`[]:A list`;`[a:A;b]`;
    `[]:(A lh_note->bool)list`;`[s:A lh_note->bool;t]`] LH_SLOT_BUILD_CALL) THEN
  REWRITE_TAC[APPEND; LENGTH; ALL2; LH_ADMISSIBLE; ARITH]);;

let LH_TWO_PEER_CALL = prove
 (`!k:num->A->bool w r J d m f u v a b x y z s t.
    let G = lh_two_bank k w r (\x. F) J d in
    lh_asks [m;f;a;b;z] [u;v;x;y;lh_asks [a;b] [s;t] (G (lh_global 1 []))]
      (G (lh_global 2 [])) =
    lh_ask (lh_ask v a s) b t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF;
    REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_BUILD_CALL] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `(\x:A. F)`;`J:num->num`;`d:num->A`;`\j:num. j = 1`;
    `\j:num. lh_row_body [] lh_two_views [2] 0`;
    `lh_two_bank (k:num->A->bool) w r (\x. F) J d`;
    `[m:A;f]`;`[u:A lh_note->bool;v]`;`[a:A;b]`;`[x:A lh_note->bool;y]`;
    `z:A`;`1`;`[a:A;b]`;`lh_slot_vector [s:A lh_note->bool;t]`] LH_SLOT_PEER_CALL) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; APPEND; LENGTH; ALL2; LH_ADMISSIBLE;
    REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_ENTRIES; ARITH] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LH_TWO_BODY; LH_ROW_NOTES; LH_NOTES; LH_FIELD_NOTES;
    LH_ROW_VALUES; LH_EVAL; LH_MASK; LENGTH; ARITH_RULE `2 = SUC(SUC 0)`;
    ARITH_RULE `1 = SUC 0`; SUB_SUC; SUB_0; LT_0; LT_SUC; LT_REFL; CONJUNCT1 LT;
    EL; HD; TL] THEN
  SIMP_TAC[LH_SLOT_SLICE; LENGTH; LT_SUC; LT_0; EL; HD; TL]);;

(* Read the source application itself. No ordinary table hypotheses
   are needed beyond membership of the two arguments to the method. *)
let LH_TWO_INSTALLED_CALL = prove
 (`!k:num->A->bool w r J d h m x y.
    let e = lh_permit r lh_two_out and E = lh_eval k w r d in
    let G = lh_two_bank k w r (\a. F) J d in
    let R = lh_notes k w r (\a. F) J G d h in
    lh_admitted lh_catalog r 3 [(lh_two_tx,[])] e /\
    MEM (lh_group 0 (lh_succ lh_zero) lh_two_views [2]
           [lh_row_body [] lh_two_views [2] 0]) e /\
    MEM (lh_checked 2 []) e /\ (!z. lh_pure (G z)) /\
    (E x IN lh_el k (lh_sort k 0) /\ E y IN lh_el k (lh_sort k 0) ==>
     R (lh_call 2 [] [m;lh_two_method;x;y;lh_call 1 [] [x;y]]) = R y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; LH_TWO_ADMITTED;
    REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_ISSUED;
    CONJUNCT2(SPEC_ALL(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_BANK_LAWS))] THEN
  STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `lh_notes (k:num->A->bool) w r (\a. F) J
     (lh_two_bank k w r (\a. F) J d) d h
     (lh_apply (lh_apply lh_two_method x) y)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LH_CALL; LH_APPS; LH_NOTES; LH_MASK; MAP;
      REWRITE_RULE[LET_DEF; LET_END_DEF; LH_ASKS; HD; TL] LH_TWO_PEER_CALL];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_RETURN) THEN
    ASM_REWRITE_TAC[]]);;

let LH_TWO_MARKED_CALL = prove
 (`!k:num->A->bool w r J m.
    let d = \i:num. lh_top k
    and h = lh_push {lh_stop 7 ([]:A list)} (\i. {}) in
    let G = lh_two_bank k w r (\a. F) J d in
    let R = lh_notes k w r (\a. F) J G d h in
    oc_sizes k ==>
    R (lh_var 1) = {} /\
    R (lh_call 2 [] [m;lh_two_method;lh_var 1;lh_var 0;
                        lh_call 1 [] [lh_var 1;lh_var 0]]) = {lh_stop 7 []}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`J:num->num`;
    `\i:num. lh_top (k:num->A->bool)`;`lh_push {lh_stop 7 ([]:A list)} (\i. {})`;
    `m:lh_term`;`lh_var 1`;`lh_var 0`] LH_TWO_INSTALLED_CALL) THEN
  SIMP_TAC[LET_DEF; LET_END_DEF; LH_EVAL; CONJUNCT1 LH_NOTES; LH_PUSH;
           ARITH_RULE `1 = SUC 0`; MATCH_MP LH_TWO_POINT (ASSUME `oc_sizes (k:num->A->bool)`)]);;

(* A marker on the second field alone. Neither index carries it.
   Even an implementation returning the second index fails this test. *)
let LH_TWO_INDEPENDENT_CALL = prove
 (`!k:num->A->bool w r J d h m z.
    let G = lh_two_bank k w r (\a. F) J d in
    let a = lh_top k and E = lh_eval k w r d
    and R = lh_notes k w r (\a. F) J G d h in
    oc_sizes k ==>
    lh_asks [E m;E lh_two_method;a;a;z]
      [R m;R lh_two_method;{};{};
       lh_asks [a;a] [{};{lh_stop 7 []}] (G (lh_global 1 []))]
      (G (lh_global 2 [])) = {lh_stop 7 []}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF;
    REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_PEER_CALL] THEN DISCH_TAC THEN
  SIMP_TAC[LH_TWO_METHOD; LH_NOTES; LH_EVAL; LH_LEVAL; LH_MASK; LH_PUSH;
    LH_ASK_TABULATE; LH_FLOW_BASE; LH_ADMISSIBLE;
    MATCH_MP LH_TWO_POINT (ASSUME `oc_sizes (k:num->A->bool)`)]);;
