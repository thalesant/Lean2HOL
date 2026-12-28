let LH_CHILD_VALUE = prove
 (`!k:num->A->bool w r d ls xs x tail s zs f.
    let p = lh_row_values d xs in
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    let E = lh_eval k w r (lh_row_values q zs) in
    lh_walk_fields k w r p (lh_inputs s) zs (lh_row_values p zs) ==>
    E (lh_child_body (LENGTH ls) (LENGTH xs + LENGTH (CONS x tail)) (LENGTH xs) s f) =
    lh_app k (lh_run_args k (E f)
       (MAP (lh_eval k w r (lh_row_values p zs)) (lh_child_args s)))
      (lh_run_args k x zs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `q = lh_row_values (d:num->A) (APPEND (APPEND ls xs) (CONS x tail))` THEN
  ABBREV_TAC `p = lh_row_values (d:num->A) xs` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `ls:A list`;`xs:A list`;`CONS (x:A) tail`;`lh_inputs s`;`zs:A list`]
    LH_METHOD_INSERTION) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[LH_TREN; LH_TSUB_LENGTH] o CONJUNCT1 o MATCH_MP LH_WALK_SEQUENCE) THEN
  FIRST_ASSUM(ASSUME_TAC o SYM o REWRITE_RULE[LH_TREN; LH_TSUB_LENGTH] o CONJUNCT1 o MATCH_MP LH_WALK_STACK) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `ls:A list`;`xs:A list`;`x:A`;`tail:A list`;`zs:A list`] LH_ROW_POSITION) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  SUBGOAL_THEN `REVERSE (list_of_seq (lh_row_values (q:num->A) zs) (LENGTH zs)) = zs`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_CHILD_BODY; LET_DEF; LET_END_DEF; LH_EVAL; LH_RUN_APPS; GSYM MAP_o; o_DEF] THEN
  ASM_REWRITE_TAC[LH_VARS; GSYM MAP_REVERSE; MAP_LIST_OF_SEQ; o_DEF; LH_EVAL; ADD_CLAUSES; ETA_AX]);;

(* Both the method codomain and the row type use this same result.
   The constructor is evaluated at the current public table. *)
let LH_METHOD_TARGET = prove
 (`!k:num->A->bool w r d ls xs ih vs j.
    let i = FST (EL j (lh_rows vs)) in
    let a = EL i vs and c = lh_row_ctor vs j in
    let q = lh_row_values d (APPEND (APPEND ls xs) ih) in
    i < LENGTH ls /\ LENGTH (lh_fields c) = LENGTH xs ==>
    lh_eval k w r q (lh_method_result vs j (LENGTH ls) (LENGTH ih)) =
    lh_app k
      (lh_run_args k (EL i ls)
        (MAP (lh_eval k w r (lh_row_values d xs)) (lh_results c)))
      (lh_run_args k (w (lh_global (lh_cname c) (MAP (lh_leval r) (lh_levels a))) [])
        (APPEND (MAP (lh_eval k w r d) (lh_fixed_args a)) xs))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!(t:lh_term). lh_eval (k:num->A->bool) w r
     (lh_row_values d (APPEND (APPEND ls xs) ih))
       (lh_weaken (LENGTH ls + LENGTH xs + LENGTH ih) t) = lh_eval k w r d t`
    ASSUME_TAC THENL
   [REWRITE_TAC[LH_WEAKEN; LH_EVAL_RENAME; GSYM LENGTH_APPEND; GSYM APPEND_ASSOC; LH_STACK_SHIFT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `lh_row_values (d:num->A) ls`;`xs:A list`;`ih:A list`] LH_STACK_VARS) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `ls:A list`;`APPEND (xs:A list) ih`;`FST (EL j (lh_rows vs))`] LH_STACK_POS) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; APPEND_ASSOC; GSYM LH_STACK_APPEND] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[LH_METHOD_RESULT; LET_DEF; LET_END_DEF; LH_EVAL;
    LH_RUN_APPS; LH_RUN_CALL; MAP_APPEND; GSYM MAP_o; o_DEF; LH_EVAL_RENAME;
    LH_INSERT_VALUES; ETA_AX]);;

let LH_IH_TARGET = prove
 (`!k:num->A->bool w r d ls xs x tail s zs.
    let p = lh_row_values d xs in
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    let n = LENGTH (lh_inputs s) and m = LENGTH xs + LENGTH (CONS x tail) in
    lh_target s < LENGTH ls /\
    lh_walk_fields k w r p (lh_inputs s) zs (lh_row_values p zs)
    ==> lh_eval k w r (lh_row_values q zs)
          (lh_child_body (LENGTH ls) m (LENGTH xs) s
             (lh_at_pos (n + m + LENGTH ls) (lh_target s))) =
        lh_app k (lh_run_args k (EL (lh_target s) ls)
          (MAP (lh_eval k w r (lh_row_values p zs)) (lh_child_args s)))
          (lh_run_args k x zs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CHILD_VALUE] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_WALK_STACK) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `ls:A list`;`APPEND (APPEND xs (CONS (x:A) tail)) zs`;`lh_target s`] LH_STACK_POS) THEN
  ASM_REWRITE_TAC[GSYM LH_STACK_APPEND; APPEND_ASSOC; LENGTH_APPEND] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPEAT (AP_TERM_TAC ORELSE AP_THM_TAC) THEN ARITH_TAC);;

let LH_ANSWER_TARGET = prove
 (`!k:num->A->bool w r d ps ls xs x tail s zs us vs peers.
    let u = lh_row_values d ps in
    let p = lh_row_values u xs in
    let q = lh_row_values u (APPEND (APPEND ls xs) (CONS x tail)) in
    let m = LENGTH xs + LENGTH (CONS x tail) in
    lh_pcount vs = LENGTH ps /\ lh_width vs = LENGTH ls /\
    lh_walk_fields k w r p (lh_inputs s) zs (lh_row_values p zs)
    ==> lh_eval k w r (lh_row_values q zs)
          (lh_answer_body us vs peers m (LENGTH xs) s) =
        lh_app k (lh_run_args k
          (lh_run_args k (w (lh_global (EL (lh_target s) peers) (MAP (lh_leval r) us)) [])
             (APPEND ps ls))
          (MAP (lh_eval k w r (lh_row_values p zs)) (lh_child_args s)))
          (lh_run_args k x zs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_ANSWER_BODY; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CHILD_VALUE;
    LH_RUN_CALL] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_WALK_STACK) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `APPEND (ps:A list) ls`;`APPEND (APPEND xs (CONS (x:A) tail)) zs`] LH_STACK_VARS) THEN
  ASM_REWRITE_TAC[GSYM LH_STACK_APPEND; APPEND_ASSOC; LENGTH_APPEND] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [SYM th]) THEN
  REPEAT (AP_TERM_TAC ORELSE AP_THM_TAC) THEN ARITH_TAC);;

let LH_ROW_ACTION = prove
 (`!k:num->A->bool w r d ls xs us vs peers j.
    let E = lh_eval k w r (lh_row_values d (APPEND ls xs)) and ss = lh_row_shapes vs j in
    LENGTH ls = lh_width vs /\ j < LENGTH (lh_rows vs) /\ LENGTH ss = LENGTH xs
    ==> E (lh_row_body us vs peers j) =
      lh_run_args k (lh_run_args k (EL (LENGTH vs + j) ls) xs)
        (MAP (\i. E (lh_recur_call us vs peers (LENGTH xs) i (EL i ss))) (lh_children ss))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_WIDTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r (lh_row_values d (APPEND ls xs))
     (lh_select_method vs j (LENGTH xs)) = EL (LENGTH vs + j) ls` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
     `ls:A list`;`xs:A list`;`LENGTH (vs:lh_view list) + j`] LH_STACK_POS) THEN
    ASM_REWRITE_TAC[LH_SELECT_METHOD; LH_AT_POS; LT_ADD_LCANCEL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REPEAT (AP_TERM_TAC ORELSE AP_THM_TAC) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `MAP (lh_eval (k:num->A->bool) w r (lh_row_values d (APPEND ls xs)))
    (lh_vars (LENGTH xs) 0) = xs` ASSUME_TAC THENL
   [REWRITE_TAC[LH_STACK_APPEND; LH_VARS; GSYM MAP_REVERSE; MAP_LIST_OF_SEQ; o_DEF;
      LH_EVAL; ADD_CLAUSES; ETA_AX; LH_STACK_TOP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_ROW_BODY; LET_DEF; LET_END_DEF; LH_RUN_APPS; MAP_APPEND;
    LH_RUN_APPEND; GSYM MAP_o; o_DEF]);;
