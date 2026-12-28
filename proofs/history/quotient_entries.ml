let LH_QUOTIENT_ENTRIES = new_definition
 `lh_quotient_entries (k:num->A->bool) (w:lh_symbol->A list->A) e <=>
    !op c ns. MEM op lh_quotient_roles /\ MEM (lh_roleof op c) e /\ MEM (lh_checked c ns) e ==>
      w (lh_global c ns) [] = lh_quotient_operation k op (lh_from_list ns)`;;

let LH_QUOTIENT_BASIC_VALUES = prove
 (`!k:num->A->bool w e. lh_quotient_entries k w e ==>
    (!i. lh_present e [lh_r_quot] /\ MEM (lh_checked (lh_id_of e lh_r_quot) [i]) e ==>
         w (lh_global (lh_id_of e lh_r_quot) [i]) [] = lh_quot_value k i) /\
    (!i. lh_present e [lh_r_mk] /\ MEM (lh_checked (lh_id_of e lh_r_mk) [i]) e ==>
         w (lh_global (lh_id_of e lh_r_mk) [i]) [] = lh_mk_value k i)`,
  REWRITE_TAC[LH_QUOTIENT_ENTRIES;LH_PRESENT;ALL] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`lh_r_quot`;`lh_id_of e lh_r_quot`;`[i:num]`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`lh_r_mk`;`lh_id_of e lh_r_mk`;`[i:num]`])] THEN
  ASM_REWRITE_TAC[LH_QUOTIENT_ROLES;MEM;LH_QUOTIENT_OPERATION;LH_FROM_LIST;LENGTH;LT;EL;HD;
    distinctness "lh_role"]);;

let LH_QUOTIENT_INPUTS_AT = prove
 (`!k:num->A->bool w l limit op n t r.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_ctor_data k w e /\ lh_quotient_entries k w e /\
    lh_quot_scheme e op n t /\ lh_reads (lh_vocab e) r t
    ==> lh_quotient_inputs k w e op r`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_QUOTIENT_BASIC_VALUES) THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
    `op:lh_role`;`n:num`;`t:lh_term`;`r:num->num`] (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_QUOTIENT_KEYS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[LH_QUOTIENT_INPUTS] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_QUOT_SCHEME]) THEN
    REWRITE_TAC[LH_PRESENT;ALL] THEN ASM_MESON_TAC[];
    DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_QUOT_SCHEME]) THEN
    ASM_REWRITE_TAC[LH_PRESENT;ALL;distinctness "lh_role"] THEN MESON_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_IDENTITY) THEN
    EXISTS_TAC `limit:num` THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_QUOT_SCHEME]) THEN
    ASM_REWRITE_TAC[LH_PRESENT;ALL;distinctness "lh_role"] THEN MESON_TAC[]]);;

let LH_QUOTIENT_SUPPLIED = prove
 (`!k:num->A->bool w l limit m r cap d op us xs out.
    let e = lh_record_run [] l and ns = MAP (lh_leval r) us in
    lh_program lh_catalog limit [] l /\ lh_ctor_data k w e /\ lh_quotient_entries k w e /\
    MEM op lh_quotient_roles /\ lh_present e [op] /\
    lh_supplied_prefix k w e m r cap d (lh_id_of e op) us xs out
    ==> w (lh_global (lh_id_of e op) ns) [] = lh_quotient_operation k op (lh_from_list ns) /\
        lh_quotient_inputs k w e op (lh_from_list ns) /\
        ?t. lh_quot_scheme e op (LENGTH ns) t /\
            lh_supplied k w r d (lh_inst (lh_actuals us) t) xs out`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_SUPPLIED_PREFIX;LH_DECL;LH_INSTANCE_OK;LH_PRESENT;ALL] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~MEM lh_templates (lh_record_run [] l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PROGRAM_NAMES]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:lh_term` (STRIP_ASSUME_TAC o
    REWRITE_RULE[ASSUME `~MEM lh_templates (lh_record_run [] l)`])) THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`op:lh_role`;
    `lh_id_of (lh_record_run [] l) op`;`MAP (lh_leval r) us`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_QUOTIENT_SIGNATURE)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_QUOTIENT_ENTRIES];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_QUOTIENT_INPUTS_AT) THEN
    MAP_EVERY EXISTS_TAC [`limit:num`;`LENGTH (MAP (lh_leval r) us)`;`t:lh_term`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `t:lh_term` THEN ASM_MESON_TAC[]]);;

let LH_QUOTIENT_MAJORS = prove
 (`!e f. lh_qmajor e f ==>
    lh_present e [lh_r_mk] /\
    (!u a rel b h. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;b;h] ==>
       lh_present e [lh_r_qind]) /\
    (!u v a rel b l h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;h] ==>
       lh_present e [lh_r_qlift])`,
  REWRITE_TAC[LH_QMAJOR;LH_PRESENT;ALL;LH_CALL;LH_APPS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[injectivity "lh_term";distinctness "lh_term"]);;
