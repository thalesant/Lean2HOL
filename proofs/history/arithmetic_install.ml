let LH_ARITHMETIC_SCHEME = prove
 (`!e op n a. lh_prim_scheme e op n a /\ MEM op lh_ops
    ==> n = 0 /\ lh_present e lh_nat_roles /\
        (lh_compare op ==> lh_present e lh_bool_roles) /\
        a = lh_arr_tm (lh_sym e lh_r_nat) (lh_arr_tm (lh_sym e lh_r_nat)
               (lh_sym e (if lh_compare op then lh_r_bool else lh_r_nat))) /\
        ~MEM op [lh_r_quot;lh_r_mk;lh_r_qind;lh_r_qlift] /\
        ~MEM op lh_text_roles /\ ~MEM op lh_nat_roles /\ ~MEM op lh_bool_roles`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `~MEM op [lh_r_quot;lh_r_mk;lh_r_qind;lh_r_qlift] /\
    ~MEM op lh_text_roles /\ ~MEM op lh_nat_roles /\ ~MEM op lh_bool_roles` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `MEM op lh_ops` THEN REWRITE_TAC[LH_OPS;MEM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[LH_NAT_ROLES; LH_BOOL_ROLES; LH_TEXT_ROLES;MEM;distinctness "lh_role"]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_PRIM_SCHEME;LH_QUOT_SCHEME] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MEM;LH_TEXT_ROLES;DE_MORGAN_THM]) THEN ASM_MESON_TAC[]);;

let LH_ARITHMETIC_INSTALL = prove
 (`!k:num->A->bool v e out op c en bt.
    oc_sizes k /\ lh_present e lh_nat_roles /\ (lh_compare op ==> lh_present e lh_bool_roles) /\
    ~MEM op lh_text_roles /\ ~MEM op lh_nat_roles /\ ~MEM op lh_bool_roles /\
    (!p. ~(p = op) ==> !i. MEM (lh_roleof p i) out <=> MEM (lh_roleof p i) e) /\
    lh_id_of out op = c /\ v (lh_global c []) [] = lh_operation_value k v e en bt op /\
    lh_operations k v e en bt /\ (lh_present e lh_text_roles ==> lh_strings k v e en)
    ==> lh_has_arithmetic k v out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!p. ~(p = op) ==> lh_id_of out p = lh_id_of e p) /\
    (!ps. ~MEM op ps ==> (lh_present out ps <=> lh_present e ps))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[LH_ID_OF];
      REWRITE_TAC[LH_PRESENT_EXISTS] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_OPERATIONS]) THEN
  SUBGOAL_THEN `!p. ~(p = op) ==> lh_val (v:lh_symbol->A list->A) out p = lh_val v e p`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LH_VAL]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_numbers (k:num->A->bool) v out en /\
    (lh_present out lh_bool_roles ==> lh_booleans k v out bt) /\
    (lh_present out lh_text_roles ==> lh_strings k v out en)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_NUMBERS]) THEN
    UNDISCH_TAC `lh_present e lh_bool_roles ==> lh_booleans (k:num->A->bool) v e bt` THEN
    UNDISCH_TAC `lh_present e lh_text_roles ==> lh_strings (k:num->A->bool) v e en` THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~MEM op lh_nat_roles` THEN UNDISCH_TAC `~MEM op lh_bool_roles` THEN
    UNDISCH_TAC `~MEM op lh_text_roles` THEN
    REWRITE_TAC[LH_NAT_ROLES;LH_BOOL_ROLES;LH_TEXT_ROLES;MEM;DE_MORGAN_THM] THEN
    REPLICATE_TAC 3 (DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (ASSUME_TAC o MATCH_MP (MESON[] `~(x:lh_role = y) ==> ~(y = x)`)))) THEN
    ASM_SIMP_TAC[LH_NUMBERS;LH_BOOLEANS;LH_STRINGS;LH_SCALAR_LIST;LH_LIST_AT_CHAR] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LH_HAS_ARITHMETIC] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`en:num->A`;`bt:bool->A`] THEN
  REWRITE_TAC[LH_OPERATIONS] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `p:lh_role` THEN STRIP_TAC THEN ASM_CASES_TAC `p:lh_role = op` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    SUBGOAL_THEN `lh_val (v:lh_symbol->A list->A) out op = lh_operation_value k v e en bt op` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[LH_VAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`e:lh_item list`;`en:num->A`;
      `bt:bool->A`;`op:lh_role`] LH_OPERATION_FULL) THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `lh_present e [p]` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEM]; ASM_SIMP_TAC[]]]);;

let LH_ARITHMETIC_CHOICE = new_definition
 `lh_arithmetic_choice (k:num->A->bool) w e op = @x.
    ?en bt. lh_operations k w e en bt /\ (lh_present e lh_text_roles ==> lh_strings k w e en) /\
            x = lh_operation_value k w e en bt op`;;

let LH_ARITHMETIC_CHOSEN = prove
 (`!k:num->A->bool w e op. lh_has_arithmetic k w e /\ lh_present e lh_nat_roles
    ==> ?en bt. lh_operations k w e en bt /\
                (lh_present e lh_text_roles ==> lh_strings k w e en) /\
                lh_arithmetic_choice k w e op = lh_operation_value k w e en bt op`,
  REWRITE_TAC[LH_ARITHMETIC_CHOICE;LH_HAS_ARITHMETIC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]);;

let LH_ARITHMETIC_AGREE = prove
 (`!k:num->A->bool w v e op en bt.
    lh_agrees (lh_vocab e) w v /\ lh_present e lh_nat_roles /\
    lh_operations k w e en bt /\ (lh_present e lh_text_roles ==> lh_strings k w e en)
    ==> lh_operations k v e en bt /\ (lh_present e lh_text_roles ==> lh_strings k v e en) /\
        lh_operation_value k v e en bt op = lh_operation_value k w e en bt op /\
        (!c. lh_nat_peer e c ==> v (lh_global c [1]) = w (lh_global c [1])) /\
        lh_val v e lh_r_nat = lh_val w e lh_r_nat`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_val (v:lh_symbol->A list->A) e lh_r_nat = lh_val w e lh_r_nat` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP LH_VAL_AGREE o CONJ (SPEC `e:lh_item list` LH_PRIM_VOCAB)) THEN
    UNDISCH_TAC `lh_present e lh_nat_roles` THEN SIMP_TAC[LH_PRESENT;LH_NAT_ROLES;ALL]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_OPS_AGREE;LH_PRIM_VOCAB];
    ASM_MESON_TAC[LH_TEXT_AGREE;LH_PRIM_VOCAB]; ASM_REWRITE_TAC[LH_OP_VALUE];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [LH_AGREES]) THEN
    REWRITE_TAC[LH_VOCAB; IN_ELIM_THM] THEN DISJ1_TAC THEN ASM_MESON_TAC[LH_NAT_PEER];
    FIRST_ASSUM ACCEPT_TAC]);;
