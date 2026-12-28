let LH_NATIVE = new_definition
 `lh_native op m n =
    if op = lh_r_add then m+n else if op = lh_r_subtract then m-n else
    if op = lh_r_mul then m*n else if op = lh_r_pow then m EXP n else
    if op = lh_r_div then m DIV n else if op = lh_r_mod then m MOD n else
    if op = lh_r_gcd then gcd(m,n) else
    if op = lh_r_land then binarysum (bitset m INTER bitset n) else
    if op = lh_r_lor then binarysum (bitset m UNION bitset n) else
    if op = lh_r_xor then binarysum ((bitset m DIFF bitset n) UNION
                                     (bitset n DIFF bitset m)) else
    if op = lh_r_shl then m * 2 EXP n else m DIV (2 EXP n)`;;

let LH_RESULT = new_definition
 `lh_result (en:num->A) bt op m n =
    if op = lh_r_beq then bt (m = n) else
    if op = lh_r_ble then bt (m <= n) else en (lh_native op m n)`;;

let LH_ROLE_DISTINCT = distinctness "lh_role";;

let LH_RESULT_IN = prove
 (`!k:num->A->bool w e en bt op.
    lh_numbers k w e en /\ (lh_compare op ==> lh_booleans k w e bt)
    ==> !m n. lh_result en bt op m n IN
       lh_el k (lh_val w e (if lh_compare op then lh_r_bool else lh_r_nat))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `op = lh_r_beq` THEN
  ASM_CASES_TAC `op = lh_r_ble` THEN
  ASM_REWRITE_TAC[LH_RESULT; LH_COMPARE; LH_ROLE_DISTINCT; LH_NUMBERS; LH_BOOLEANS; LH_COORDS] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let LH_OP_VALUE = new_definition
 `lh_operation_value (k:num->A->bool) w e en bt op =
    lh_transport_op k (lh_val w e lh_r_nat) en (lh_result en bt op)`;;

let LH_OPERATION_FULL = prove
 (`!k:num->A->bool w e en bt op.
    oc_sizes k /\ lh_numbers k w e en /\ (lh_compare op ==> lh_booleans k w e bt)
    ==> lh_operation_value k w e en bt op IN
        lh_el k (lh_arrow k (lh_val w e lh_r_nat) (lh_arrow k (lh_val w e lh_r_nat)
                    (lh_val w e (if lh_compare op then lh_r_bool else lh_r_nat)))) /\
        (!m n. lh_twice k (lh_operation_value k w e en bt op) (en m) (en n) =
               lh_result en bt op m n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_OP_VALUE] THEN
  MATCH_MP_TAC LH_TRANSPORT_FULL THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC LH_RESULT_IN THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY COND_CASES_TAC THEN ASM_MESON_TAC[LH_NUMBERS; LH_BOOLEANS]);;

let LH_NUMERAL_CHAIN = prove
 (`!i k:num->A->bool w r d e en t j.
    lh_numbers k w e en /\ lh_eval k w r d t = en j ==>
    lh_eval k w r d (lh_succs e i t) = en (i+j)`,
  INDUCT_TAC THEN REWRITE_TAC[LH_SUCCS; ITER; ADD; LH_EVAL; LH_EVAL_SYM] THENL
   [SIMP_TAC[]; REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
      `d:num->A`;`e:lh_item list`;`en:num->A`;`t:lh_term`;`j:num`]) THEN
    ASM_REWRITE_TAC[LH_SUCCS] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `lh_numbers (k:num->A->bool) w e en` THEN
    REWRITE_TAC[LH_NUMBERS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let LH_DIGIT_VALUE = prove
 (`!k:num->A->bool w r d e en t n. lh_numbers k w e en /\ lh_digits e t n
    ==> lh_eval k w r d t = en n`,
  REWRITE_TAC[LH_DIGITS] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`n:num`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
     `d:num->A`;`e:lh_item list`;`en:num->A`;`lh_sym e lh_r_z`;`0`] LH_NUMERAL_CHAIN) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; LH_EVAL_SYM] THEN ASM_MESON_TAC[LH_NUMBERS];
    MATCH_MP_TAC LH_NUMERAL_CHAIN THEN ASM_REWRITE_TAC[LH_EVAL] THEN ASM_MESON_TAC[LH_NUMBERS]]);;

let LH_CLOSED_RESULT = prove
 (`!k:num->A->bool w r d e en bt op i j.
    lh_numbers k w e en /\ (lh_compare op ==> lh_booleans k w e bt)
    ==> lh_eval k w r d (lh_arith e op i j) = lh_result en bt op i j`,
  REWRITE_TAC[LH_COMPARE; LH_ARITH; LH_RESULT; LH_NATIVE; LH_TRUTH;
              LH_NUMBERS; LH_BOOLEANS] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `op = lh_r_beq` THEN
  ASM_CASES_TAC `op = lh_r_ble` THEN ASM_REWRITE_TAC[LH_ROLE_DISTINCT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_EVAL; LH_EVAL_SYM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let LH_OPERATIONS = new_definition
 `lh_operations (k:num->A->bool) w e en bt <=>
    lh_numbers k w e en /\
    (lh_present e lh_bool_roles ==> lh_booleans k w e bt) /\
    (!op. MEM op lh_ops /\ lh_present e [op] ==> !m n.
        lh_twice k (lh_val w e op) (en m) (en n) = lh_result en bt op m n)`;;

let LH_OPERATIONS_INSTALL = prove
 (`!k:num->A->bool w e en bt. oc_sizes k /\ lh_numbers k w e en /\
    (lh_present e lh_bool_roles ==> lh_booleans k w e bt) /\
    (!op. MEM op lh_ops /\ lh_present e [op] ==>
       (lh_compare op ==> lh_present e lh_bool_roles) /\
       lh_val w e op = lh_operation_value k w e en bt op)
    ==> lh_operations k w e en bt`,
  REWRITE_TAC[LH_OPERATIONS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
     `en:num->A`;`bt:bool->A`;`op:lh_role`] LH_OPERATION_FULL) THEN ASM_SIMP_TAC[]);;
