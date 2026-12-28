let LH_TEXT_ENTRIES_NEXT = prove
 (`!k:num->A->bool raw fallback limit l t.
    let handler = lh_block_handler k (lh_primitive_update k (lh_text_update k fallback)) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    lh_agrees (lh_vocab e) w (lh_advance k raw handler e w t)
    ==> lh_text_entries k w e /\
        lh_text_entries k (lh_advance k raw handler e w t) (lh_record_out e t)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TEXT_ENTRIES_AT) THEN
    EXISTS_TAC `limit:num` THEN REWRITE_TAC[LH_TABLE_HISTORY] THEN
    ASM_MESON_TAC[LH_PREFIX_READY;LH_READY_PREFIX];
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TEXT_ENTRIES_AT) o
        MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TABLE_HISTORY_STEP)) THEN
    REWRITE_TAC[LH_PREFIX_TABLE;LH_FOLD_APPEND;LH_PROGRAM_APPEND;LH_RECORD_RUN;LH_BUILD]]);;

let LH_TEXT_EXPORT = prove
 (`!k:num->A->bool w l limit t op c n a b v.
    let e = lh_record_run [] l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_prepared e /\ lh_ctor_data k w e /\
    lh_has_arithmetic k w e /\ lh_text_entries k w e /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ MEM op lh_text_ops /\ lh_prim_scheme e op n a /\
    lh_agrees (lh_vocab e) w v /\ v (lh_global c []) [] = lh_text_value k w e op c /\
    n = 0 /\ b = lh_postulate
    ==> !s d. lh_backs e t s ==>
        let ns = list_of_seq s n in
        v (lh_global c ns) [] IN lh_el k (lh_eval k v (lh_from_list ns) d a) /\
        (!x. b = lh_open_def x ==> v (lh_global c ns) [] = lh_eval k v (lh_from_list ns) d x)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[list_of_seq;distinctness "lh_body"] THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
      `t:lh_tx#lh_item list#(lh_item list)list`;`op:lh_role`;`c:num`;`n:num`;`a:lh_term`;`b:lh_body`;
      `s:num->num`] (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_READS)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`lh_record_run [] l`;`op:lh_role`;`n:num`;`a:lh_term`;
    `k:num->A->bool`;`v:lh_symbol->A list->A`;`lh_from_list []`;`d:num->A`;
    `s:num->num`;`d:num->A`] LH_TEXT_TYPE_STATIC) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> SUBST1_TAC(SYM(SPEC `d:num->A`
    (MATCH_MP (ISPECL [`a:lh_term`;`lh_vocab (lh_record_run [] l)`;`k:num->A->bool`] LH_EVAL_AGREE) (CONJ p q)))))) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TEXT_VALUE_IN) THEN
  MAP_EVERY EXISTS_TAC [`limit:num`;`t:lh_tx#lh_item list#(lh_item list)list`;`n:num`;`b:lh_body`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let LH_TEXT_AFTER = prove
 (`!k:num->A->bool v l limit t.
    let e = lh_record_run [] l in
    let out = lh_record_out e t in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_step_check lh_catalog limit e t /\
    lh_ctor_data k v out /\ lh_text_entries k v out /\
    (lh_present out lh_text_roles ==> !bs. v (lh_bytes bs) [] = lh_byte_value k out bs)
    ==> !en. lh_numbers k v out en /\ lh_present out lh_text_roles ==> lh_strings k v out en`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `APPEND l [t:lh_tx#lh_item list#(lh_item list)list]`;`limit:num`;`en:num->A`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_STRINGS)) THEN
  ASM_SIMP_TAC[LH_PROGRAM_APPEND;LH_PROGRAM;LH_RECORD_RUN;LH_TEXT_ENTRIES_FULL]);;
