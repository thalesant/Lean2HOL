let LH_HISTORY_QUOTIENT = prove
 (`!k:num->A->bool raw limit l t op c n a b.
    let handler = lh_block_handler k (lh_combined_update k) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ MEM op lh_quotient_roles
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_HERE)
    o CONJUNCT1 o GEN_REWRITE_RULE I [LH_ARITHMETIC_PREFIX]) THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A` and
    e = `lh_record_run [] l` and w = `lh_prefix_table (k:num->A->bool) raw (lh_block_handler k (lh_combined_update k)) l`
    and t = `t:lh_tx#lh_item list#(lh_item list)list` in
  let v = `lh_advance (k:num->A->bool) raw (lh_block_handler k (lh_combined_update k)) (lh_record_run [] l)
            (lh_prefix_table k raw (lh_block_handler k (lh_combined_update k)) l) t` and
      out = `lh_record_out (lh_record_run [] l) t` in
  let info = [`limit:num`;e;t;`op:lh_role`;`c:num`;`n:num`;`a:lh_term`;`b:lh_body`] in
  MAP_EVERY (fun th -> MP_TAC(SPECL info (REWRITE_RULE[LET_DEF; LET_END_DEF] th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)]) [LH_BUILTIN_SHAPE;LH_BUILTIN_PAGES] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_QUOTIENT_EXCLUDES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_ARITHMETIC_PREFIX]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_REALIZED_PREFIX]) THEN
  FIRST_ASSUM(ASSUME_TAC o el 1 o CONJUNCTS o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  SUBGOAL_THEN (mk_eq(v,list_mk_comb
    (`lh_quotient_table:(num->A->bool)->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_role->num->lh_symbol->A list->A`,
       [k;w;t;`op:lh_role`;`c:num`]))) (LABEL_TAC "advance") THENL
   [SUBGOAL_THEN `~lh_inductive_record t` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LH_INDUCTIVE_RECORD;distinctness "lh_tx"];
      ASM_SIMP_TAC[LH_ADVANCE;LH_DECIDE;LH_HANDLER_OTHER] THEN
      MATCH_MP_TAC LH_QUOTIENT_UPDATE_AT THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_comb(`lh_agrees:(lh_symbol->bool)->(lh_symbol->A list->A)->(lh_symbol->A list->A)->bool`,
    [mk_comb(`lh_vocab`,e);w;v])) ASSUME_TAC THENL
   [USE_THEN "advance" SUBST1_TAC THEN MATCH_MP_TAC LH_QUOTIENT_TABLE_AGREES THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [k;raw;`limit:num`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;t]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_QUOTIENT_ENTRIES_NEXT)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL ([k;v;`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`] @ tl(tl info))
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_AFTER_QUOTIENT)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[]; MATCH_MP_TAC LH_NO_NEW_BLOCKS THEN MAP_EVERY EXISTS_TAC [e;w] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]; STRIP_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_ADVANCE) THEN
  MAP_EVERY EXISTS_TAC (tl(tl(tl info))) THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC LH_KEEP_OPERATIONS THEN MAP_EVERY EXISTS_TAC [w;e;`op:lh_role`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_KEEP_STRINGS) THEN
  MAP_EVERY EXISTS_TAC [w;`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`op:lh_role`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
