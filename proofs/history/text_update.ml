let LH_TEXT_UPDATE = new_definition
 `lh_text_update (k:num->A->bool) fallback e w t =
    if ?op c n a b. FST (t:lh_tx#lh_item list#(lh_item list)list) = lh_builtin op c n a b /\
       MEM op lh_text_ops
    then @v. ?op c n a b. FST t = lh_builtin op c n a b /\
       v = lh_text_table k w (lh_record_out e t) (c,lh_text_value k w e op c)
    else fallback e w t`;;

let LH_TEXT_UPDATE_AT = prove
 (`!k:num->A->bool fallback e w t op c n a b.
    FST t = lh_builtin op c n a b /\ MEM op lh_text_ops ==>
      lh_primitive_update k (lh_text_update k fallback) e w t =
      lh_text_table k w (lh_record_out e t) (c,lh_text_value k w e op c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~MEM op lh_ops` ASSUME_TAC THENL
   [UNDISCH_TAC `MEM op lh_text_ops` THEN REWRITE_TAC[LH_TEXT_OPS;MEM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[LH_OPS;MEM;distinctness "lh_role"]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ISPECL [`k:num->A->bool`;
    `lh_text_update (k:num->A->bool) fallback`;`e:lh_item list`;`w:lh_symbol->A list->A`]
    LH_PRIMITIVE_AT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[LH_TEXT_UPDATE; injectivity "lh_tx"] THEN
  COND_CASES_TAC THENL [MATCH_MP_TAC SELECT_UNIQUE THEN GEN_TAC THEN MESON_TAC[]; ASM_MESON_TAC[]]);;

let LH_HISTORY_TEXT_VALUE = prove
 (`!k:num->A->bool raw fallback limit l op.
    let handler = lh_block_handler k (lh_primitive_update k (lh_text_update k fallback)) in
    let e = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    lh_table_history k raw handler limit l /\ MEM op lh_text_ops /\ lh_present e [op]
    ==> lh_val v e op = lh_text_value k v e op (lh_id_of e op)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_PRESENT;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A` and
    next = `lh_primitive_update (k:num->A->bool) (lh_text_update k fallback)` and
    e = `lh_record_run [] l` and c = `lh_id_of (lh_record_run [] l) op` in
  MP_TAC(ISPECL [k;raw;next;`limit:num`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;
    `op:lh_role`;c;`[]:num list`] (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_ACCESS)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `MEM op lh_text_ops` THEN REWRITE_TAC[LH_TEXT_OPS;MEM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[LH_BASE_ROLE;LH_NAT_ROLES;LH_BOOL_ROLES;APPEND;MEM;
     distinctness "lh_role"]; ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[LH_VAL] THEN
  MP_TAC(ISPECL [k;`xs:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
    `t:lh_tx#lh_item list#(lh_item list)list`;`op:lh_role`;c;`n:num`;`a:lh_term`;`b:lh_body`;
    `lh_prefix_table (k:num->A->bool) raw
       (lh_block_handler k (lh_primitive_update k (lh_text_update k fallback))) xs`;
    `lh_prefix_table (k:num->A->bool) raw
       (lh_block_handler k (lh_primitive_update k (lh_text_update k fallback))) l`;e]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TEXT_VALUE_LATER)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  UNDISCH_THEN `l = APPEND xs (CONS (t:lh_tx#lh_item list#(lh_item list)list) ys)` (K ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> REWRITE_TAC[MATCH_MP LH_TEXT_UPDATE_AT (CONJ p q)])) THEN
  REWRITE_TAC[LH_TEXT_TABLE]);;
