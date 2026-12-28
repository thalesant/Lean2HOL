let LH_COMMON_ANSWER = new_definition
 `lh_common_answer (k:num->A->bool) w e m b cap wide ps h vs xs ls =
    let d = lh_row_values (\j. lh_star k) xs in
    let exp = APPEND e (lh_permit b (lh_headers m wide)) in
    let pick = lh_pick_row e exp m b cap wide ps h vs and ev = lh_eval k w b in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let node = lh_compiled_node k w e m b cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let goal = \w. lh_el k (lh_motive_code k ls (FST w) (SND w)) in
    let act = lh_run_method k ev d rows (\z. EL (LENGTH vs + z) ls) in
    lh_answer sys goal act`;;

let LH_PEER_END = new_definition
 `lh_peer_end (ans:A list->A list->(num#A list)#A->A) count vs i (u:num->A) =
    let n = LENGTH (lh_indices (lh_spec (EL i vs))) in
    let t = u o (\j. SUC n + j) in
    let d = t o (\j. lh_width vs + j) in
    let xs = REVERSE (list_of_seq d count) and ls = REVERSE (list_of_seq t (lh_width vs)) in
    let ix = REVERSE (list_of_seq (u o (\j. 1 + j)) n) in
    ans xs ls ((i,ix),u 0)`;;

let LH_PEER_END_READ = prove
 (`!ans count vs i d xs ls ix x:A.
    let u = lh_row_values d (APPEND (APPEND xs ls) (APPEND ix [x])) in
    LENGTH xs = count /\ LENGTH ls = lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs)))
    ==> lh_peer_end ans count vs i u = ans xs ls ((i,ix),x)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PEER_END] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM (ASSUME `LENGTH (xs:A list) = count`);
    GSYM (ASSUME `LENGTH (ls:A list) = lh_width vs`);
    GSYM (ASSUME `LENGTH (ix:A list) = LENGTH (lh_indices (lh_spec (EL i vs)))`)] THEN
  REWRITE_TAC[REWRITE_RULE[o_DEF] (ISPECL [`APPEND (xs:A list) ls`;`ix:A list`;`x:A`;`d:num->A`]
    LH_STACK_DROP) |> GEN_REWRITE_RULE LAND_CONV [GSYM o_DEF]] THEN
  REWRITE_TAC[LH_STACK_APPEND; LH_STACK_SHIFT; LH_STACK_TOP] THEN
  REWRITE_TAC[GSYM (ARITH_RULE `SUC 0 = 1`);
    REWRITE_RULE[LENGTH] (ISPECL [`d:num->A`;`[x:A]`] LH_STACK_SHIFT) |> GEN `d:num->A`;
    LH_STACK_TOP] THEN REWRITE_TAC[LH_ROW_VALUES; LENGTH; EL; HD; ARITH]);;

let LH_PEER_RESULT_READ = prove
 (`!k:num->A->bool y r vs i d ls ix x.
    let u = lh_row_values d (APPEND ls (APPEND ix [x])) in
    i < LENGTH vs /\ LENGTH ls = lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs)))
    ==> lh_eval k y r u (lh_peer_result vs i) = lh_motive_code k ls (i,ix) x`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PEER_RESULT; LH_RUN_APPS; LH_MOTIVE_CODE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH (ls:A list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LH_WIDTH] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `ls:A list`;`APPEND (ix:A list) [x]`;`i:num`] LH_STACK_POS) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ARITH_RULE `n + SUC 0 = SUC n`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LH_STACK_APPEND] THEN
  MP_TAC(ISPECL [`APPEND (ix:A list) [x]`;`lh_row_values (d:num->A) ls`] LH_STACK_TOP) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ARITH_RULE `n + SUC 0 = SUC n`;
    LH_VARS; GSYM MAP_REVERSE; MAP_LIST_OF_SEQ; o_DEF; LH_EVAL; ADD_CLAUSES;
    ETA_AX; LH_STACK_APPEND] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LH_RUN_APPEND; LH_RUN_ARGS]);;
