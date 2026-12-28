(* Count widths in the order in which entries were pushed. The tail
   after the first fields can contain later fields and hypotheses. *)
let LH_STACK_APPEND = prove
 (`!xs ys d:num->A. lh_row_values d (APPEND xs ys) = lh_row_values (lh_row_values d xs) ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; LH_STACK_CONS] THEN
  REWRITE_TAC[LH_ROW_VALUES; LENGTH; LT; SUB_0; FUN_EQ_THM]);;

let LH_STACK_INPUTS = prove
 (`!zs:A list d f.
    lh_row_values d zs o ITER (LENGTH zs) lh_rup f = lh_row_values (d o f) zs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_STACK_CONS; LENGTH; ITER_ALT; LH_PUSH_RENAME] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; LH_ROW_VALUES; LENGTH; LT; SUB_0]);;

let LH_INSERT_VALUES = prove
 (`!d:num->A ls xs tail.
    lh_row_values d (APPEND (APPEND ls xs) tail) o
      lh_insert_prefix (LENGTH ls) (LENGTH xs + LENGTH tail) (LENGTH xs) =
    lh_row_values d xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; LH_INSERT_PREFIX;
    ARITH_RULE `(x+y)-x = y`;
    GSYM ADD_ASSOC; LH_STACK_TAIL] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; LH_ROW_VALUES; LENGTH_APPEND] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < n ==> i < m+n`;
      ARITH_RULE `i < n ==> (m+n)-SUC i = m+(n-SUC i)`; EL_APPEND; LE_ADD;
      GSYM NOT_LE; ADD_SUB2];
    REWRITE_TAC[LH_ROW_VALUES; LENGTH_APPEND] THEN
    ASM_REWRITE_TAC[LT_ADD_RCANCEL; ARITH_RULE `i+m < m+n <=> i < n`;
      ARITH_RULE `(i+m)-(m+n) = i-n`]]);;

let LH_WALK_STACK = prove
 (`!es k:num->A->bool w r d xs u. lh_walk_fields k w r d es xs u
    ==> LENGTH xs = LENGTH es /\ u = lh_row_values d xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WALK_FIELDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; LH_ROW_VALUES; LENGTH; LT; SUB_0];
    ASM_REWRITE_TAC[LH_STACK_CONS; LENGTH] THEN ASM_MESON_TAC[]]);;

let LH_WALK_TREN = prove
 (`!es k:num->A->bool w r d f xs.
    lh_walk_fields k w r d (lh_tren f es) xs (lh_row_values d xs) <=>
    lh_walk_fields k w r (d o f) es xs (lh_row_values (d o f) xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_TREN; LH_TSUB; LH_WALK_FIELDS] THENL
   [REPEAT GEN_TAC THEN ASM_CASES_TAC `xs:A list = []` THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; LH_ROW_VALUES; LENGTH; LT; SUB_0]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `h:lh_entry` (cases "lh_entry")) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[LH_EMAP; LH_ENTRY_INJ; distinctness "lh_entry"; LH_LIFT_REN;
    GSYM LH_TREN; GSYM LH_RENAME_AS_SUB; LH_EVAL_RENAME] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  ASM_CASES_TAC `xs:A list = []` THENL
   [ASM_REWRITE_TAC[NOT_CONS_NIL]; ALL_TAC] THEN
  MP_TAC(ISPEC `xs:A list` list_CASES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CONS_11; LH_STACK_CONS] THEN CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  ASM_REWRITE_TAC[LH_PUSH_RENAME; LH_EVAL_RENAME]);;

(* At a method, ls comprises motives and preceding methods, and tail
   includes fields and earlier hypotheses. At a row ls has full width
   and tail contains fields only. zs gives the actual input values. *)
let LH_METHOD_INSERTION = prove
 (`!k:num->A->bool w r d ls xs tail es zs.
    let f = lh_insert_prefix (LENGTH ls) (LENGTH xs + LENGTH tail) (LENGTH xs) in
    let p = lh_row_values d xs and q = lh_row_values d (APPEND (APPEND ls xs) tail) in
    (lh_walk_fields k w r q (lh_tren f es) zs (lh_row_values q zs) <=>
     lh_walk_fields k w r p es zs (lh_row_values p zs)) /\
    lh_row_values q zs o ITER (LENGTH zs) lh_rup f = lh_row_values p zs /\
    (!t. lh_eval k w r (lh_row_values q zs) (lh_rename (ITER (LENGTH zs) lh_rup f) t) =
         lh_eval k w r (lh_row_values p zs) t)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_WALK_TREN; LH_INSERT_VALUES; LH_STACK_INPUTS;
    LH_EVAL_RENAME]);;

let LH_ROW_POSITION = prove
 (`!k:num->A->bool w r d ls xs x tail zs.
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    lh_eval k w r (lh_row_values q zs)
      (lh_at_pos (LENGTH zs + (LENGTH xs + LENGTH (CONS x tail))) (LENGTH xs)) = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; LH_AT_POS; LH_EVAL; LENGTH;
    ARITH_RULE `(n+(i+SUC j))-SUC i = n+j`;
    GSYM LH_STACK_APPEND; LH_STACK_TAIL] THEN
  SUBGOAL_THEN `CONS (x:A) tail = APPEND [x] tail` SUBST1_TAC THENL
   [REWRITE_TAC[APPEND]; REWRITE_TAC[APPEND_ASSOC]] THEN
  MP_TAC(ISPECL [`tail:A list`;`APPEND (APPEND (ls:A list) xs) [x]`;`d:num->A`;
    `0`] LH_STACK_TAIL) THEN REWRITE_TAC[ADD_CLAUSES; LH_STACK_MAJOR]);;

let LH_STACK_SHIFT = prove
 (`!d:num->A xs. lh_row_values d xs o (\i. LENGTH xs + i) = d`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; LH_ROW_VALUES;
    ARITH_RULE `~(n+i < n)`; ADD_SUB2]);;

let LH_STACK_TOP = prove
 (`!xs:A list d. REVERSE (list_of_seq (lh_row_values d xs) (LENGTH xs)) = xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; list_of_seq; LH_STACK_CONS; REVERSE_APPEND;
      REVERSE; APPEND] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[CONS_11] THEN
  MP_TAC(ISPECL [`lh_push (h:A) d`;`t:A list`] LH_STACK_SHIFT) THEN
  DISCH_THEN(MP_TAC o C AP_THM `0`) THEN REWRITE_TAC[o_THM; ADD_CLAUSES; LH_PUSH]);;

let LH_STACK_VARS = prove
 (`!k:num->A->bool w r d xs tail.
    MAP (lh_eval k w r (lh_row_values d (APPEND xs tail)))
        (lh_vars (LENGTH xs) (LENGTH tail)) = xs`,
  REWRITE_TAC[LH_VARS; GSYM MAP_REVERSE; MAP_LIST_OF_SEQ; o_DEF; LH_EVAL;
    LH_STACK_TAIL; ETA_AX; LH_STACK_TOP]);;

let LH_STACK_POS = prove
 (`!k:num->A->bool w r d xs tail i. i < LENGTH xs ==>
    lh_eval k w r (lh_row_values d (APPEND xs tail))
       (lh_at_pos (LENGTH xs + LENGTH tail) i) = EL i xs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_AT_POS; LH_EVAL] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < n ==> (n+m)-SUC i = m+(n-SUC i)`; LH_STACK_TAIL] THEN
  ASM_SIMP_TAC[LH_ROW_VALUES; ARITH_RULE `i < n ==> n-SUC i < n`;
    ARITH_RULE `i < n ==> n-SUC(n-SUC i) = i`]);;
