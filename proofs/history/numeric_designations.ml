let LH_NUMBER_TABLE = new_definition
 `lh_number_table (k:num->A->bool) w out z =
    if ?n. z = lh_number n then
      (\args:A list. ITER (@n. z = lh_number n)
        (lh_app k (lh_val w out lh_r_s)) (lh_val w out lh_r_z))
    else w z`;;

let LH_NUMBER_AGREES = prove
 (`!k:num->A->bool w e out. ~lh_present e lh_nat_roles
    ==> lh_agrees (lh_vocab e) w (lh_number_table k w out)`,
  REWRITE_TAC[LH_AGREES; LH_NUMBER_TABLE; LH_VOCAB; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(CHOOSE_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[distinctness "lh_symbol"]) THEN ASM_MESON_TAC[]);;

let LH_NUMBER_EQUATIONS = prove
 (`!k:num->A->bool w out.
    (!n. lh_number_table k w out (lh_number n) [] =
         ITER n (lh_app k (lh_val w out lh_r_s)) (lh_val w out lh_r_z)) /\
    (!e role. lh_val (lh_number_table k w out) e role = lh_val w e role)`,
  REWRITE_TAC[LH_VAL; LH_NUMBER_TABLE; distinctness "lh_symbol"; LH_SYMBOL_INJ;
    EXISTS_REFL; SELECT_REFL] THEN MESON_TAC[]);;

let LH_ASSIGN_NUMBERS = prove
 (`!k:num->A->bool w out.
    lh_val w out lh_r_nat IN lh_class k 1 /\
    lh_counting (lh_el k (lh_val w out lh_r_nat)) (lh_val w out lh_r_z)
      (lh_app k (lh_val w out lh_r_s))
    ==> lh_numbers k (lh_number_table k w out) out
       (\n. ITER n (lh_app k (lh_val w out lh_r_s)) (lh_val w out lh_r_z))`,
  REWRITE_TAC[LH_NUMBERS; LH_NUMBER_EQUATIONS; ITER] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ACCEPT_TAC o MATCH_MP LH_NAT_COORDS));;

let LH_ROLE_TRIPLE = prove
 (`!e out i j k a b c.
    out = APPEND e (MAP2 lh_roleof [i;j;k] [a;b;c]) /\
    (!op d. MEM op [i;j;k] ==> ~MEM (lh_roleof op d) e) /\
    ~(i = j) /\ ~(i = k) /\ ~(j = k)
    ==> ~lh_present e [i;j;k] /\ lh_present out [i;j;k] /\
        lh_id_of out i = a /\ lh_id_of out j = b /\ lh_id_of out k = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!d. ~MEM (lh_roleof i d) e) /\ (!d. ~MEM (lh_roleof j d) e) /\
                (!d. ~MEM (lh_roleof k d) e)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_PRESENT_EXISTS; LH_ID_OF; MAP2; MEM_APPEND; MEM; injectivity "lh_item"] THEN
  REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC SELECT_UNIQUE THEN GEN_TAC) THEN ASM_MESON_TAC[]);;

let LH_NAT_DESIGNATION = prove
 (`!k:num->A->bool raw next cap l cs out.
    let handler = lh_block_handler k next in
    let w = lh_prefix_table k raw handler l and e = lh_record_run [] l in
    lh_realized_prefix k raw handler cap l /\ lh_designate e lh_nat_roles cs out
    ==> ~lh_present e lh_nat_roles /\ lh_present out lh_nat_roles /\
        lh_agrees (lh_vocab e) w (lh_number_table k w out) /\
        (?en. lh_numbers k (lh_number_table k w out) out en)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_DESIGNATE; LH_BASE_DATA; LH_NAT_ROLES; LH_BOOL_ROLES;
    CONS_11; distinctness "lh_role"] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lh_record_run [] l`;`out:lh_item list`;`lh_r_nat`;`lh_r_z`;`lh_r_s`;
    `a:num`;`z:num`;`s:num`] LH_ROLE_TRIPLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[distinctness "lh_role"]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`next:lh_item list->(lh_symbol->A list->A)->
      (lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`;
      `cap:num`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;`a:num`;`z:num`;`s:num`;
      `[lh_assume (lh_const_tm a [])]:lh_entry list`;`nr:num list`] (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_BASE_PAIR_VALUES)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM LH_NAT_ROLES; GSYM LH_BOOL_ROLES]) THEN
  REWRITE_TAC[GSYM LH_NAT_ROLES; GSYM LH_BOOL_ROLES] THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]];
    DISCH_THEN(MP_TAC o REWRITE_RULE[] o CONJUNCT1)] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(MATCH_MP_TAC LH_NUMBER_AGREES THEN FIRST_ASSUM ACCEPT_TAC) THEN
  EXISTS_TAC `\n. ITER n (lh_app k (lh_val (lh_prefix_table (k:num->A->bool) raw
    (lh_block_handler k next) l) out lh_r_s))
    (lh_val (lh_prefix_table k raw (lh_block_handler k next) l) out lh_r_z)` THEN
  MATCH_MP_TAC LH_ASSIGN_NUMBERS THEN ASM_REWRITE_TAC[LH_VAL]);;

let LH_BOOL_DESIGNATION = prove
 (`!k:num->A->bool raw next cap l cs out.
    let handler = lh_block_handler k next in
    let w = lh_prefix_table k raw handler l and e = lh_record_run [] l in
    lh_realized_prefix k raw handler cap l /\ lh_designate e lh_bool_roles cs out
    ==> ~lh_present e lh_bool_roles /\ lh_present out lh_bool_roles /\
        (?bt. lh_booleans k w out bt)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_DESIGNATE; LH_BASE_DATA; LH_NAT_ROLES; LH_BOOL_ROLES;
    CONS_11; distinctness "lh_role"] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lh_record_run [] l`;`out:lh_item list`;`lh_r_bool`;`lh_r_false`;`lh_r_true`;
    `a:num`;`x:num`;`y:num`] LH_ROLE_TRIPLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[distinctness "lh_role"]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`next:lh_item list->(lh_symbol->A list->A)->
      (lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`;
      `cap:num`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;`a:num`;`x:num`;`y:num`;
      `[]:lh_entry list`;`nr:num list`] (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_BASE_PAIR_VALUES)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM LH_NAT_ROLES; GSYM LH_BOOL_ROLES]) THEN
  REWRITE_TAC[GSYM LH_NAT_ROLES; GSYM LH_BOOL_ROLES] THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]];
    DISCH_THEN(MP_TAC o REWRITE_RULE[] o CONJUNCT2)] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[LH_BOOLEANS] THEN
  EXISTS_TAC `\p. if p then lh_val (lh_prefix_table (k:num->A->bool) raw
    (lh_block_handler k next) l) out lh_r_true
    else lh_val (lh_prefix_table k raw (lh_block_handler k next) l) out lh_r_false` THEN
  ASM_REWRITE_TAC[LH_VAL]);;
