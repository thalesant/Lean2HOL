let LH_TEXT_OPS = new_definition
 `lh_text_ops = [lh_r_char;lh_r_str;lh_r_ofnat;lh_r_oflist]`;;

let LH_TEXT_SCHEME = prove
 (`!e op n a. MEM op lh_text_ops /\ lh_prim_scheme e op n a ==>
    n = 0 /\ ~lh_base_role op /\ ~MEM op lh_ops /\ MEM op lh_text_roles /\
    ~MEM op lh_nat_roles /\ ~MEM op lh_bool_roles /\
    ~MEM op [lh_r_quot;lh_r_mk;lh_r_qind;lh_r_qlift] /\
    ((op = lh_r_char /\ a = lh_type_one) \/
     (op = lh_r_str /\ a = lh_type_one) \/
     (op = lh_r_ofnat /\ lh_present e (CONS lh_r_char lh_nat_roles) /\
       a = lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_char)) \/
     (op = lh_r_oflist /\ lh_present e [lh_r_list;lh_r_nil;lh_r_cons;lh_r_str;lh_r_char] /\
       a = lh_arr_tm (lh_call (lh_id_of e lh_r_list) [lh_zero] [lh_sym e lh_r_char])
                     (lh_sym e lh_r_str)))`,
  REWRITE_TAC[LH_TEXT_OPS;MEM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[LH_BASE_ROLE;LH_NAT_ROLES;LH_BOOL_ROLES;LH_OPS;LH_TEXT_ROLES;APPEND;
    LH_PRIM_SCHEME;LH_QUOT_SCHEME;MEM;distinctness "lh_role"] THEN SIMP_TAC[]);;

let LH_TEXT_VALUE = new_definition
 `lh_text_value (k:num->A->bool) w e op c =
    if op = lh_r_char then lh_character_type k c
    else if op = lh_r_str then lh_string_type k c
    else if op = lh_r_ofnat then
      lh_to_character k (lh_id_of e lh_r_char) (lh_val w e lh_r_nat) (\n. w (lh_number n) [])
    else lh_to_string k (lh_id_of e lh_r_char) (lh_id_of e lh_r_str)
       (lh_list_at_char k w e lh_r_list) (lh_list_at_char k w e lh_r_nil)
       (lh_list_at_char k w e lh_r_cons)`;;

let LH_TEXT_TABLE = new_recursive_definition LH_SYMBOL_RECURSION
 `(!k:num->A->bool w:lh_symbol->A list->A e c f i. lh_text_table k w e c (lh_projection f i) = w (lh_projection f i)) /\
  (!k:num->A->bool w e c j ns. lh_text_table k w e c (lh_global j ns) =
       if j = FST c /\ ns = [] then (\args. SND c) else w (lh_global j ns)) /\
  (!k:num->A->bool w e c n. lh_text_table k w e c (lh_number n) = w (lh_number n)) /\
  (!k:num->A->bool w e c bs. lh_text_table k w e c (lh_bytes bs) =
       if lh_present e lh_text_roles then (\args. lh_byte_value k e bs) else w (lh_bytes bs)) /\
  (!k:num->A->bool w e c n. lh_text_table k w e c (lh_operation n) = w (lh_operation n))`;;

let LH_TEXT_TABLE_AGREES = prove
 (`!k:num->A->bool e w out c v.
    ~lh_present e lh_text_roles /\ ~(lh_global c [] IN lh_vocab e)
    ==> lh_agrees (lh_vocab e) w (lh_text_table k w out (c,v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_AGREES] THEN
  MATCH_MP_TAC LH_SYMBOL_INDUCT THEN REWRITE_TAC[LH_TEXT_TABLE] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[]; RULE_ASSUM_TAC(REWRITE_RULE[LH_TEXT_ROLES;LH_VOCAB;
     IN_ELIM_THM;distinctness "lh_symbol"]) THEN ASM_MESON_TAC[]]);;

let LH_LIST_INPUTS = prove
 (`!e out w:lh_symbol->A list->A v.
    lh_stable_roles e out /\ lh_agrees (lh_vocab e) w v /\
    lh_present e [lh_r_list;lh_r_nil;lh_r_cons;lh_r_str;lh_r_char] /\
    (!op. MEM op [lh_r_list;lh_r_nil;lh_r_cons] ==> MEM (lh_checked (lh_id_of e op) [0]) e)
    ==> lh_id_of out lh_r_char = lh_id_of e lh_r_char /\
        lh_id_of out lh_r_str = lh_id_of e lh_r_str /\
        (!k:num->A->bool op. MEM op [lh_r_list;lh_r_nil;lh_r_cons] ==>
           lh_list_at_char k v out op = lh_list_at_char k w e op)`,
  REWRITE_TAC[LH_STABLE_ROLES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!op. MEM op [lh_r_list;lh_r_nil;lh_r_cons;lh_r_str;lh_r_char] ==>
           lh_id_of out op = lh_id_of e op` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_val (v:lh_symbol->A list->A) out lh_r_char = lh_val w e lh_r_char`
    ASSUME_TAC THENL
   [REWRITE_TAC[LH_VAL] THEN ASM_SIMP_TAC[MEM] THEN
    FIRST_ASSUM(MP_TAC o SPEC `lh_r_char` o MATCH_MP LH_VAL_AGREE o
      CONJ (SPEC `e:lh_item list` LH_PRIM_VOCAB)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_PRESENT;ALL]) THEN ASM_REWRITE_TAC[LH_PRESENT; ALL;LH_VAL]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEM;LH_LIST_AT_CHAR] THEN
  SUBGOAL_THEN `!op. MEM op [lh_r_list;lh_r_nil;lh_r_cons] ==>
      (w:lh_symbol->A list->A) (lh_global (lh_id_of e op) [0]) = v (lh_global (lh_id_of e op) [0])`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [LH_AGREES]) THEN
    REWRITE_TAC[LH_VOCAB;IN_ELIM_THM] THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MEM]]);;

let LH_OFNAT_INPUTS = prove
 (`!e out w:lh_symbol->A list->A v.
    lh_stable_roles e out /\ lh_agrees (lh_vocab e) w v /\
    lh_present e (CONS lh_r_char lh_nat_roles)
    ==> lh_id_of out lh_r_char = lh_id_of e lh_r_char /\
        lh_val v out lh_r_nat = lh_val w e lh_r_nat /\
        (\n. v (lh_number n) []) = (\n. w (lh_number n) [])`,
  REWRITE_TAC[LH_STABLE_ROLES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `lh_r_nat` o MATCH_MP LH_VAL_AGREE o
    CONJ (SPEC `e:lh_item list` LH_PRIM_VOCAB)) THEN
  SUBGOAL_THEN `lh_id_of out lh_r_char = lh_id_of e lh_r_char /\
    lh_id_of out lh_r_nat = lh_id_of e lh_r_nat` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM;LH_NAT_ROLES]; ALL_TAC] THEN
  REWRITE_TAC[LH_VAL] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_PRESENT;ALL;LH_NAT_ROLES]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `lh_number (x:num)` o GEN_REWRITE_RULE I [LH_AGREES]) THEN
  ANTS_TAC THENL [MP_TAC(SPEC `e:lh_item list` LH_PRIM_VOCAB) THEN
    REWRITE_TAC[LH_PRIM_SUPPORT] THEN ASM_MESON_TAC[LH_PRESENT;ALL]; SIMP_TAC[]]);;

let LH_TEXT_VALUE_LATER = prove
 (`!k:num->A->bool xs limit t op c n a b w v out.
    let e = lh_record_run [] xs in
    lh_program lh_catalog limit [] xs /\ lh_prepared e /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ lh_prim_scheme e op n a /\ MEM op lh_text_ops /\
    lh_stable_roles e out /\ lh_agrees (lh_vocab e) w v
    ==> lh_text_value k v out op c = lh_text_value k w e op c`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> STRIP_ASSUME_TAC(MATCH_MP LH_TEXT_SCHEME (CONJ p q)))) THEN
  ASM_REWRITE_TAC[LH_TEXT_VALUE; distinctness "lh_role"] THENL
   [FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> FIRST_ASSUM(fun r ->
      STRIP_ASSUME_TAC(MATCH_MP LH_OFNAT_INPUTS (CONJ p (CONJ q r)))))) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
      `t:lh_tx#lh_item list#(lh_item list)list`;`c:num`;`n:num`;`a:lh_term`;`b:lh_body`]
      (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_OFLIST_KEY)) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`0`]
      (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_LIST_GRANTS)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`lh_record_run [] xs`;`out:lh_item list`;`w:lh_symbol->A list->A`;
      `v:lh_symbol->A list->A`] LH_LIST_INPUTS) THEN
    ASM_REWRITE_TAC[MEM] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_SIMP_TAC[]]]);;
