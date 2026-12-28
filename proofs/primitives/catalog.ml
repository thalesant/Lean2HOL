(* Normal forms of the fourteen logical bodies. The only auxiliary
   declaration is the level-one instance of the designated Nat recursor.
   All decisions and previous-answer projections have been inlined. *)
let LH_BODY_TM = new_definition
 `lh_body_tm e c op =
    if op = lh_r_add then lh_add_term e c else
    if op = lh_r_subtract then lh_subtract_term e c else
    if op = lh_r_mul then lh_mul_term e c else
    if op = lh_r_pow then lh_pow_term e c else
    if op = lh_r_div then lh_div_term e c else
    if op = lh_r_mod then lh_mod_term e c else
    if op = lh_r_gcd then lh_gcd_term e c else
    if op = lh_r_land then lh_land_term e c else
    if op = lh_r_lor then lh_lor_term e c else
    if op = lh_r_xor then lh_xor_term e c else
    if op = lh_r_shl then lh_shl_term e c else
    if op = lh_r_shr then lh_shr_term e c else
    if op = lh_r_beq then lh_eq_test_term e c else
    lh_ble_term e c`;;

let LH_BODY_DEPS = new_definition
 `lh_body_deps op =
    if op = lh_r_mul then [lh_r_add] else
    if op = lh_r_pow then [lh_r_mul] else
    if op = lh_r_div then [lh_r_subtract] else
    if op = lh_r_mod then [lh_r_subtract] else
    if op = lh_r_gcd then [lh_r_mod] else
    if op = lh_r_land then [lh_r_div;lh_r_add;lh_r_mod] else
    if op = lh_r_lor then [lh_r_div;lh_r_add;lh_r_mod] else
    if op = lh_r_xor then [lh_r_div;lh_r_add;lh_r_mod] else
    if op = lh_r_shl then [lh_r_mul] else
    if op = lh_r_shr then [lh_r_div] else
    []`;;

let LH_NAT_PEER = new_definition
 `lh_nat_peer e c <=>
    MEM (lh_checked c [1]) e /\
    ?v rows. MEM (lh_group 1 (lh_param 0) [v] [c] rows) e /\
       lh_name (lh_owner v) = lh_id_of e lh_r_nat`;;

(* Both kinds of evidence concern the predecessor alone. In particular
   the fresh numerical rule and the fresh delta are unavailable here. *)
let LH_CATALOG = new_definition
 `lh_catalog e op (name:num) t <=>
    MEM op lh_ops /\ lh_present e lh_nat_roles /\
    (lh_compare op ==> lh_present e lh_bool_roles) /\
    ((lh_present e (lh_body_deps op) /\ ?c. lh_nat_peer e c /\
        (t = lh_body_tm e c op \/
         !r. ?b a. lh_derives e 0 r b (lh_eq [] t (lh_body_tm e c op) a))) \/
     ((!r. ?b. lh_derives e 0 r b (lh_eq [] t t
         (lh_arr_tm (lh_sym e lh_r_nat) (lh_arr_tm (lh_sym e lh_r_nat)
          (lh_sym e (if lh_compare op then lh_r_bool else lh_r_nat)))))) /\
      (!r i j. ?b a. lh_derives e 0 r b (lh_eq []
         (lh_apply (lh_apply t (lh_numeral i)) (lh_numeral j)) (lh_arith e op i j) a))))`;;

let LH_CATALOG_OPEN = prove
 (`!e r cap op name n a t out.
    lh_transaction lh_catalog e r cap (lh_builtin op name n a (lh_open_def t)) out <=>
    lh_ordinary_ok e r cap name n a (lh_open_def t) /\ lh_prim_scheme e op n a /\
    (!i. ~MEM (lh_roleof op i) e) /\ lh_catalog e op name t /\
    out = APPEND e [lh_sig name n a;lh_roleof op name;lh_delta name n t]`,
  REWRITE_TAC[LH_TRANSACTION; LH_PUBLIC_BODY; distinctness "lh_body"; injectivity "lh_body";
              UNWIND_THM2; UNWIND_THM1; LH_CATALOG] THEN MESON_TAC[]);;

let LH_DEPS_EARLIER = prove
 (`!op. MEM op lh_ops ==> ~MEM op (lh_body_deps op) /\
    (!j. MEM j (lh_body_deps op) ==> MEM j lh_ops /\ ~lh_compare j)`,
  GEN_TAC THEN REWRITE_TAC[LH_OPS; MEM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_BODY_DEPS; LH_ROLE_DISTINCT; MEM; LH_COMPARE] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_ROLE_DISTINCT]);;

let LH_EARLY_MATH = prove
 (`!k:num->A->bool w e en bt op.
    lh_operations k w e en bt /\ MEM op lh_ops /\ lh_present e (lh_body_deps op)
    ==> ALL (lh_uses_op k w e en) (lh_body_deps op)`,
  REWRITE_TAC[GSYM ALL_MEM; LH_PRESENT; LH_OPERATIONS] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `MEM (x:lh_role) lh_ops /\ ~lh_compare x` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_DEPS_EARLIER]; ALL_TAC] THEN
  REWRITE_TAC[LH_USES_OP] THEN REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:lh_role`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_COMPARE; DE_MORGAN_THM]) THEN
  ASM_SIMP_TAC[MEM; LH_RESULT] THEN ASM_MESON_TAC[]);;

let LH_BODY_EVAL = prove
 (`!k:num->A->bool w e r d c en bt op.
    oc_sizes k /\ lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    (lh_compare op ==> lh_booleans k w e bt) /\
    ALL (lh_uses_op k w e en) (lh_body_deps op) /\ MEM op lh_ops
    ==> lh_eval k w r d (lh_body_tm e c op) = lh_operation_value k w e en bt op`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_OPS; MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
       (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))))) THEN
  POP_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[LH_BODY_DEPS; LH_BODY_TM; LH_ROLE_DISTINCT; LH_COMPARE; ALL] THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `r:num->num`;`d:num->A`;`c:num`;`en:num->A`] LH_ADD_LINK);
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `r:num->num`;`d:num->A`;`c:num`;`en:num->A`] LH_SUBTRACT_LINK);
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `r:num->num`;`d:num->A`;`c:num`;`en:num->A`] LH_MUL_LINK);
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `r:num->num`;`d:num->A`;`c:num`;`en:num->A`] LH_POW_LINK);
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `r:num->num`;`d:num->A`;`c:num`;`en:num->A`] LH_DIV_LINK);
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `r:num->num`;`d:num->A`;`c:num`;`en:num->A`] LH_MOD_LINK);
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `r:num->num`;`d:num->A`;`c:num`;`en:num->A`] LH_GCD_LINK);
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `r:num->num`;`d:num->A`;`c:num`;`en:num->A`] LH_LAND_LINK);
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `r:num->num`;`d:num->A`;`c:num`;`en:num->A`] LH_LOR_LINK);
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `r:num->num`;`d:num->A`;`c:num`;`en:num->A`] LH_XOR_LINK);
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `r:num->num`;`d:num->A`;`c:num`;`en:num->A`] LH_SHL_LINK);
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `r:num->num`;`d:num->A`;`c:num`;`en:num->A`] LH_SHR_LINK);
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `r:num->num`;`d:num->A`;`c:num`;`en:num->A`;`bt:bool->A`] LH_BEQ_LINK);
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `r:num->num`;`d:num->A`;`c:num`;`en:num->A`;`bt:bool->A`] LH_BLE_LINK)] THEN
  ASM_REWRITE_TAC[LH_LINK; LH_OP_VALUE; LH_TRANSPORT_OP; LH_ARROW_MAP; LH_RESULT;
    LH_NATIVE; LH_ROLE_DISTINCT; LH_ADD_ALL; LH_SUBTRACT_ALL; LH_MUL_ALL; LH_POW_ALL;
    LH_DIV_ALL; LH_MOD_ALL; LH_GCD_ALL; LH_LAND_ALL; LH_LOR_ALL; LH_XOR_ALL;
    LH_SHL_ALL; LH_SHR_ALL; LH_BEQ_ALL; LH_BLE_ALL]);;
