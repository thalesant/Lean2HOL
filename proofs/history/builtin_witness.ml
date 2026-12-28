let LH_BUILTIN_ISSUE = prove
 (`!e a op c n t b limit out ns.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_builtin op c n t b /\ lh_same_keys (lh_record_out e a) out /\
    MEM (lh_checked c ns) out
    ==> MEM (lh_checked c ns) (lh_contribution a) /\
        LENGTH ns = n /\ (!j u. MEM (lh_sig c j u) out <=> j = n /\ u = t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> MP_TAC(MATCH_MP
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_PAGES) (CONJ p q)))) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `ss:(num->num)list` (LABEL_TAC "pages")) THEN
  SUBGOAL_THEN `(!j u. ~MEM (lh_sig c j u) e) /\ ~MEM (lh_checked c ns) e`
    STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_FRESH;LH_PREPARED;LH_BOUND_NAMES; MEM]) THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `c:num` o GEN_REWRITE_RULE I [LH_SAME_KEYS]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LH_NAMED] THEN MAP_EVERY EXISTS_TAC [`n:num`;`t:lh_term`] THEN
    ASM_REWRITE_TAC[MEM_APPEND;LH_PAGES_INFO]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `MEM (lh_checked c ns) (lh_record_out e a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_OUT_CONTRIBUTION;MEM_APPEND];
    UNDISCH_TAC `MEM (lh_checked c ns) (lh_record_out e a)` THEN
    ASM_REWRITE_TAC[distinctness "lh_item";MEM_APPEND;LH_PAGES_INFO] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ];
    ASM_REWRITE_TAC[distinctness "lh_item";MEM_APPEND;LH_PAGES_INFO]]);;

let LH_BUILTIN_WITNESS = prove
 (`!l limit op c ns.
    let out = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ ~lh_base_role op /\
    MEM (lh_roleof op c) out /\ MEM (lh_checked c ns) out
    ==> ?xs a ys t b.
        let e = lh_record_run [] xs in
        let s = lh_select_levels e a ns in
        l = APPEND xs (CONS a ys) /\ FST a = lh_builtin op c (LENGTH ns) t b /\
        lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
        lh_backs e a s /\ list_of_seq s (LENGTH ns) = ns /\
        lh_prim_scheme e op (LENGTH ns) t /\ lh_reads (lh_vocab e) s t /\
        (!j u. MEM (lh_sig c j u) out <=> j = LENGTH ns /\ u = t)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`op:lh_role`;`c:num`]
    LH_BUILTIN_ORIGIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PROGRAM_APPEND]) THEN
  MP_TAC(SPECL [`lh_record_run [] xs`;`a:lh_tx#lh_item list#(lh_item list)list`;`op:lh_role`;
    `c:num`;`n:num`;`t:lh_term`;`b:lh_body`;`limit:num`;`lh_record_run [] (APPEND xs (CONS a ys))`;
    `ns:num list`] LH_BUILTIN_ISSUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_backs (lh_record_run [] xs) a (lh_select_levels (lh_record_run [] xs) a ns) /\
    list_of_seq (lh_select_levels (lh_record_run [] xs) a ns) (LENGTH ns) = ns` MP_TAC THENL
   [MATCH_MP_TAC LH_SELECT_SUPPORTED THEN ASM_MESON_TAC[LH_BACKING_KEY]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `a:lh_tx#lh_item list#(lh_item list)list`;`ys:(lh_tx#lh_item list#(lh_item list)list)list`;
    `t:lh_term`;`b:lh_body`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
    `a:lh_tx#lh_item list#(lh_item list)list`;`op:lh_role`;`c:num`;`n:num`;`t:lh_term`;
    `b:lh_body`;`lh_select_levels (lh_record_run [] xs) a ns`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_READS)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
