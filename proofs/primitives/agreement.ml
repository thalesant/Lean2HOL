(* Literal keys and nullary head keys are stable under subsequent
   extension. Quotient domains are tested at the new arguments. *)
let LH_PRIM_SUPPORT = new_definition
 `lh_prim_support e s <=>
    (lh_present e lh_nat_roles ==> !n. lh_number n IN s) /\
    (lh_present e lh_text_roles ==> !bs. lh_bytes bs IN s) /\
    (!op. lh_present e [op] ==> lh_global (lh_id_of e op) [] IN s) /\
    (lh_present e lh_text_roles ==>
      !op. MEM op [lh_r_list;lh_r_nil;lh_r_cons] ==> lh_global (lh_id_of e op) [0] IN s)`;;

let LH_VAL_AGREE = prove
 (`!e s w:lh_symbol->A list->A v.
    lh_prim_support e s /\ lh_agrees s w v
    ==> !op. lh_present e [op] ==> lh_val v e op = lh_val w e op`,
  REWRITE_TAC[LH_PRIM_SUPPORT; LH_AGREES; LH_VAL] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let LH_OPS_AGREE = prove
 (`!k:num->A->bool w v e en bt s.
    lh_prim_support e s /\ lh_agrees s w v /\ lh_present e lh_nat_roles /\
    lh_operations k w e en bt ==> lh_operations k v e en bt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:lh_item list`;`s:lh_symbol->bool`;`w:lh_symbol->A list->A`;
    `v:lh_symbol->A list->A`] LH_VAL_AGREE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. (v:lh_symbol->A list->A) (lh_number n) = w (lh_number n)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PRIM_SUPPORT; LH_AGREES]; ALL_TAC] THEN
  UNDISCH_TAC `lh_operations (k:num->A->bool) w e en bt` THEN
  UNDISCH_TAC `lh_present e lh_nat_roles` THEN
  REWRITE_TAC[LH_OPERATIONS; LH_NUMBERS; LH_BOOLEANS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_PRESENT; ALL]) THEN
  REWRITE_TAC[LH_NAT_ROLES; LH_BOOL_ROLES; LH_PRESENT; ALL] THEN
  STRIP_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[]);;

let LH_TEXT_AGREE = prove
 (`!k:num->A->bool w v e en s.
    lh_prim_support e s /\ lh_agrees s w v /\ lh_present e lh_nat_roles /\
    lh_present e lh_text_roles /\ lh_strings k w e en ==> lh_strings k v e en`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:lh_item list`;`s:lh_symbol->bool`;`w:lh_symbol->A list->A`;
    `v:lh_symbol->A list->A`] LH_VAL_AGREE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(!bs. (v:lh_symbol->A list->A) (lh_bytes bs) = w (lh_bytes bs)) /\
    (!op. MEM op [lh_r_list;lh_r_nil;lh_r_cons] ==>
       v (lh_global (lh_id_of e op) [0]) = w (lh_global (lh_id_of e op) [0]))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_PRIM_SUPPORT; LH_AGREES]; ALL_TAC] THEN
  UNDISCH_TAC `lh_strings (k:num->A->bool) w e en` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_NAT_ROLES; LH_TEXT_ROLES; LH_PRESENT; ALL]) THEN
  ASM_SIMP_TAC[LH_STRINGS; LH_SCALAR_LIST; LH_LIST_AT_CHAR; MEM]);;

let LH_PRIMITIVE_EXTENSION = prove
 (`!k:num->A->bool w e m r cap s.
    oc_sizes k /\ lh_prim_support e s /\ lh_primitives_ready k w e m r cap /\
    (!v. lh_agrees s w v ==> lh_q_domains k v e m r cap)
    ==> !v q. lh_agrees s w v ==> lh_primitive_laws k v e m r cap q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_PRIMITIVES_STABLE THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[LH_PRIMITIVES_READY] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `lh_primitives_ready (k:num->A->bool) w e m r cap` THEN
  ASM_REWRITE_TAC[LH_PRIMITIVES_READY] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`en:num->A`;`bt:bool->A`] THEN
  CONJ_TAC THENL [MATCH_MP_TAC LH_OPS_AGREE; DISCH_TAC THEN MATCH_MP_TAC LH_TEXT_AGREE] THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`s:lh_symbol->bool`] THEN ASM_SIMP_TAC[]);;
