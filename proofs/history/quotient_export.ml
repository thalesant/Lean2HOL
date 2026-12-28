let LH_QUOTIENT_GRANTED_VALUE = prove
 (`!k:num->A->bool w l limit op c ns a d.
    let e = lh_record_run [] l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ctor_data k w e /\
    lh_quotient_entries k w e /\ MEM op lh_quotient_roles /\
    MEM (lh_roleof op c) e /\ MEM (lh_checked c ns) e /\ MEM (lh_sig c (LENGTH ns) a) e
    ==> w (lh_global c ns) [] IN lh_el k (lh_eval k w (lh_from_list ns) d a)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`op:lh_role`;
    `c:num`;`ns:num list`] (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_QUOTIENT_SIGNATURE)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `a:lh_term = t` SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`op:lh_role`;`c:num`;`ns:num list`] o GEN_REWRITE_RULE I
     [LH_QUOTIENT_ENTRIES]) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC LH_QUOTIENT_TYPED THEN MAP_EVERY EXISTS_TAC [`lh_record_run [] l`;`LENGTH (ns:num list)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_QUOTIENT_INPUTS_AT) THEN
  MAP_EVERY EXISTS_TAC [`limit:num`;`LENGTH (ns:num list)`;`t:lh_term`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let LH_BUILTIN_GRANTS = prove
 (`!e t op c n a b s.
    let out = lh_record_out e t in
    lh_backs e t s /\ FST t = lh_builtin op c n a b ==>
    MEM (lh_roleof op c) out /\ MEM (lh_checked c (list_of_seq s n)) out /\ MEM (lh_sig c n a) out`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_BACKS]) THEN
  ASM_REWRITE_TAC[LH_TRANSACTION; APPEND_LCANCEL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `MEM (lh_checked c (list_of_seq s n)) (lh_contribution t)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_BACKS_ISSUE THEN MAP_EVERY EXISTS_TAC [`e:lh_item list`;`a:lh_term`] THEN
    ASM_REWRITE_TAC[MEM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_OUT_CONTRIBUTION;MEM_APPEND] THEN
  ASM_REWRITE_TAC[LH_CONTRIBUTION;MEM_APPEND;MEM]);;

let LH_NUMBERS_EQUAL = prove
 (`!k:num->A->bool v e out en en'.
    lh_numbers k v e en /\ lh_numbers k v out en' ==> en = en'`,
  REWRITE_TAC[LH_NUMBERS;FUN_EQ_THM] THEN MESON_TAC[]);;

let LH_KEEP_STRINGS = prove
 (`!k:num->A->bool w l limit v out op.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_has_arithmetic k w e /\ lh_agrees (lh_vocab e) w v /\
    ~MEM op lh_nat_roles /\ ~MEM op lh_text_roles /\
    (!p. ~(p = op) ==> !i. MEM (lh_roleof p i) out <=> MEM (lh_roleof p i) e)
    ==> !en. lh_numbers k v out en /\ lh_present out lh_text_roles ==> lh_strings k v out en`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_present (lh_record_run [] l) lh_text_roles` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_PRESENT_EXISTS]) THEN
    REWRITE_TAC[LH_PRESENT_EXISTS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_present (lh_record_run [] l) lh_nat_roles` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_TEXT_NAT]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `lh_present (lh_record_run [] l) lh_nat_roles`)
    o CONJUNCT2 o GEN_REWRITE_RULE I [LH_HAS_ARITHMETIC]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
     `v:lh_symbol->A list->A`;`lh_record_run [] l`;`op:lh_role`;`en':num->A`;`bt:bool->A`]
     LH_ARITHMETIC_AGREE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `en:num->A = en'` SUBST1_TAC THENL
   [ASM_MESON_TAC[LH_NUMBERS_EQUAL;LH_OPERATIONS]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. ~(p = op) ==> lh_id_of out p = lh_id_of (lh_record_run [] l) p`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LH_ID_OF]; ALL_TAC] THEN
  UNDISCH_TAC `~MEM op lh_nat_roles` THEN UNDISCH_TAC `~MEM op lh_text_roles` THEN
  REWRITE_TAC[LH_NAT_ROLES;LH_TEXT_ROLES;MEM;DE_MORGAN_THM] THEN
  REPLICATE_TAC 2 (DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN
    (ASSUME_TAC o MATCH_MP (MESON[] `~(x:lh_role = y) ==> ~(y = x)`)))) THEN
  UNDISCH_TAC `lh_strings (k:num->A->bool) v (lh_record_run [] l) en'` THEN
  ASM_SIMP_TAC[LH_STRINGS;LH_SCALAR_LIST;LH_LIST_AT_CHAR;LH_VAL]);;

let LH_AFTER_QUOTIENT = prove
 (`!k:num->A->bool v l limit t op c n a b.
    let e = lh_record_run [] l in
    let out = lh_record_out e t in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ MEM op lh_quotient_roles /\ b = lh_postulate /\
    lh_ctor_data k v out /\ lh_quotient_entries k v out
    ==> (!u m r cap. lh_agrees (lh_vocab out) v u ==> lh_q_domains k u out m r cap) /\
        (!s d. lh_backs e t s ==>
          let ns = list_of_seq s n in
          v (lh_global c ns) [] IN lh_el k (lh_eval k v (lh_from_list ns) d a) /\
          (!x. b = lh_open_def x ==> v (lh_global c ns) [] = lh_eval k v (lh_from_list ns) d x))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `APPEND l [t:lh_tx#lh_item list#(lh_item list)list]`;`limit:num`] in
  CONJ_TAC THENL
   [MP_TAC(ISPECL args (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_QUOTIENT_CALLERS)) THEN
    ASM_REWRITE_TAC[LH_PROGRAM_APPEND;LH_PROGRAM;LH_RECORD_RUN];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> STRIP_ASSUME_TAC(MATCH_MP
      (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_GRANTS) (CONJ p q)))) THEN
    MP_TAC(ISPECL (args @ [`op:lh_role`;`c:num`;`list_of_seq (s:num->num) n`;`a:lh_term`;`d:num->A`])
      (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_QUOTIENT_GRANTED_VALUE)) THEN
    ASM_REWRITE_TAC[LH_PROGRAM_APPEND;LH_PROGRAM;LH_RECORD_RUN;LENGTH_LIST_OF_SEQ;distinctness "lh_body"]]);;
