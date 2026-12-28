let LH_HISTORY_TEXT = prove
 (`!k:num->A->bool raw fallback limit l t op c n a b.
    let handler = lh_block_handler k (lh_primitive_update k (lh_text_update k fallback)) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ MEM op lh_text_ops
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_HERE)
    o CONJUNCT1 o GEN_REWRITE_RULE I [LH_ARITHMETIC_PREFIX]) THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A` and
    e = `lh_record_run [] l` and w = `lh_prefix_table (k:num->A->bool) raw (lh_block_handler k (lh_primitive_update k (lh_text_update k fallback))) l`
    and t = `t:lh_tx#lh_item list#(lh_item list)list` in
  let v = `lh_advance (k:num->A->bool) raw (lh_block_handler k (lh_primitive_update k (lh_text_update k fallback))) (lh_record_run [] l)
            (lh_prefix_table k raw (lh_block_handler k (lh_primitive_update k (lh_text_update k fallback))) l) t` and
      out = `lh_record_out (lh_record_run [] l) t` in
  let info = [`limit:num`;e;t;`op:lh_role`;`c:num`;`n:num`;`a:lh_term`;`b:lh_body`] in
  MAP_EVERY (fun th -> MP_TAC(SPECL info (REWRITE_RULE[LET_DEF; LET_END_DEF] th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)]) [LH_BUILTIN_SHAPE;LH_BUILTIN_PAGES] THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
    (MATCH_MP LH_TEXT_SCHEME (CONJ p q)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_ARITHMETIC_PREFIX]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_REALIZED_PREFIX]) THEN
  FIRST_ASSUM(ASSUME_TAC o el 1 o CONJUNCTS o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  let value = list_mk_comb(`lh_text_value:(num->A->bool)->(lh_symbol->A list->A)->lh_item list->lh_role->num->A`,
     [k;w;e;`op:lh_role`;`c:num`]) in
  SUBGOAL_THEN (mk_eq(v,list_mk_comb
    (`lh_text_table:(num->A->bool)->(lh_symbol->A list->A)->lh_item list->(num#A)->lh_symbol->A list->A`,
       [k;w;out;mk_pair(`c:num`,value)]))) (LABEL_TAC "advance") THENL
   [SUBGOAL_THEN `~lh_inductive_record t` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LH_INDUCTIVE_RECORD;distinctness "lh_tx"];
      ASM_SIMP_TAC[LH_ADVANCE;LH_DECIDE;LH_HANDLER_OTHER] THEN
      MATCH_MP_TAC LH_TEXT_UPDATE_AT THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_comb(`lh_agrees:(lh_symbol->bool)->(lh_symbol->A list->A)->(lh_symbol->A list->A)->bool`,
    [mk_comb(`lh_vocab`,e);w;v])) ASSUME_TAC THENL
   [USE_THEN "advance" SUBST1_TAC THEN MATCH_MP_TAC LH_TEXT_TABLE_AGREES THEN
    ASM_REWRITE_TAC[LH_PRESENT_EXISTS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [k;raw;
    `fallback:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`;
    `limit:num`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;t]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TEXT_ENTRIES_NEXT)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_ADVANCE) THEN
  MAP_EVERY EXISTS_TAC (tl(tl(tl info))) THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC LH_KEEP_OPERATIONS THEN MAP_EVERY EXISTS_TAC [w;e;`op:lh_role`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TEXT_AFTER) THEN EXISTS_TAC `limit:num` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC LH_NO_NEW_BLOCKS THEN MAP_EVERY EXISTS_TAC [e;w] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "advance" SUBST1_TAC THEN SIMP_TAC[LH_TEXT_TABLE]];
    MATCH_MP_TAC LH_UNCHANGED_QUOTIENT THEN MAP_EVERY EXISTS_TAC [w;e;`op:lh_role`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TEXT_EXPORT) THEN
    MAP_EVERY EXISTS_TAC [w;`limit:num`;`op:lh_role`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "advance" SUBST1_TAC THEN REWRITE_TAC[LH_TEXT_TABLE]; ASM_MESON_TAC[]]]);;

let LH_TEXT_RECORD = new_definition
 `lh_text_record t <=>
    lh_arithmetic_record t \/ ?op c n a b. FST t = lh_builtin op c n a b /\ MEM op lh_text_ops`;;

let LH_TEXT_ADVANCE = prove
 (`!k:num->A->bool raw fallback limit l t.
    let handler = lh_block_handler k (lh_primitive_update k (lh_text_update k fallback)) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    lh_raw_test k w raw (lh_contribution t) (FST t) /\ lh_text_record t
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_TEXT_RECORD] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_ARITHMETIC_ADVANCE) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_TEXT) THEN
    MAP_EVERY EXISTS_TAC [`op:lh_role`;`c:num`;`n:num`;`a:lh_term`;`b:lh_body`] THEN ASM_REWRITE_TAC[]]);;

let LH_TEXT_HISTORY_SOUND = prove
 (`!k:num->A->bool raw limit l.
    let handler = lh_block_handler k (lh_primitive_update k (lh_text_update k (\e w t. w))) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ax k raw handler [] (lh_initial k) l /\
    ALL lh_text_record l
    ==> lh_arithmetic_prefix k raw handler limit l /\ lh_live k e w /\
        lh_predicate_complete k w e /\
        (!m r cap g x y t. lh_derives e m r cap (lh_eq g x y t) ==> lh_holds k w r g x y t) /\
        (!xs ys. l = APPEND xs ys ==>
          lh_arithmetic_prefix k raw handler limit xs /\
          lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs) w)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ACCEPTED_RESULT) THEN
  EXISTS_TAC `lh_text_record` THEN ASM_REWRITE_TAC[] THEN
  MATCH_ACCEPT_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TEXT_ADVANCE));;
