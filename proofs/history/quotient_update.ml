let LH_QUOTIENT_TABLE = new_recursive_definition LH_SYMBOL_RECURSION
 `(!k:num->A->bool w:lh_symbol->A list->A t op c j ns.
    lh_quotient_table k w t op c (lh_global j ns) =
       if j = c /\ MEM (lh_checked j ns) (lh_contribution t)
       then (\args. lh_quotient_operation k op (lh_from_list ns)) else w (lh_global j ns)) /\
  (!k:num->A->bool w:lh_symbol->A list->A t op c f i. lh_quotient_table k w t op c (lh_projection f i) = w (lh_projection f i)) /\
  (!k:num->A->bool w:lh_symbol->A list->A t op c n. lh_quotient_table k w t op c (lh_number n) = w (lh_number n)) /\
  (!k:num->A->bool w:lh_symbol->A list->A t op c bs. lh_quotient_table k w t op c (lh_bytes bs) = w (lh_bytes bs)) /\
  (!k:num->A->bool w:lh_symbol->A list->A t op c n. lh_quotient_table k w t op c (lh_operation n) = w (lh_operation n))`;;

let LH_QUOTIENT_TABLE_AGREES = prove
 (`!k:num->A->bool w e t op c. (!ns. ~(lh_global c ns IN lh_vocab e))
    ==> lh_agrees (lh_vocab e) w (lh_quotient_table k w t op c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_AGREES] THEN
  MATCH_MP_TAC LH_SYMBOL_INDUCT THEN REWRITE_TAC[LH_QUOTIENT_TABLE] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let LH_QUOTIENT_UPDATE = new_definition
 `lh_quotient_update (k:num->A->bool) (e:lh_item list) w t =
    @v. ?op c n a b. FST t = lh_builtin op c n a b /\
                     v = lh_quotient_table k w t op c`;;

let LH_COMBINED_UPDATE = new_definition
 `lh_combined_update (k:num->A->bool) =
    lh_primitive_update k (lh_text_update k (lh_quotient_update k))`;;

let LH_QUOTIENT_EXCLUDES = prove
 (`!op. MEM op lh_quotient_roles ==>
    ~lh_base_role op /\ ~MEM op lh_ops /\ ~MEM op lh_text_ops /\
    ~MEM op lh_nat_roles /\ ~MEM op lh_bool_roles /\ ~MEM op lh_text_roles`,
  REWRITE_TAC[LH_QUOTIENT_ROLES;MEM] THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_BASE_ROLE;LH_OPS;LH_TEXT_OPS;LH_NAT_ROLES;LH_BOOL_ROLES;
    LH_TEXT_ROLES;APPEND;MEM;distinctness "lh_role"]);;

let LH_QUOTIENT_UPDATE_AT = prove
 (`!k:num->A->bool e w t op c n a b.
    FST t = lh_builtin op c n a b /\ MEM op lh_quotient_roles ==>
      lh_combined_update k e w t = lh_quotient_table k w t op c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_QUOTIENT_EXCLUDES) THEN
  REWRITE_TAC[LH_COMBINED_UPDATE] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LH_PRIMITIVE_AT th]) THEN
  ASM_REWRITE_TAC[LH_TEXT_UPDATE; injectivity "lh_tx"] THEN
  COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_QUOTIENT_UPDATE;injectivity "lh_tx"] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN GEN_TAC THEN MESON_TAC[]);;

let LH_COMBINED_ENTRIES = prove
 (`!k:num->A->bool raw limit l.
    let handler = lh_block_handler k (lh_combined_update k) in
    let e = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    lh_table_history k raw handler limit l ==> lh_quotient_entries k v e`,
  REWRITE_TAC[LET_DEF;LET_END_DEF; LH_QUOTIENT_ENTRIES] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_QUOTIENT_EXCLUDES) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`lh_combined_update (k:num->A->bool)`;
    `limit:num`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;`op:lh_role`;
    `c:num`;`ns:num list`] (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_ACCESS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_TABLE_HISTORY]) THEN
  SUBGOAL_THEN `lh_same_keys (lh_record_out (lh_record_run [] xs) t) (lh_record_run [] l)`
    ASSUME_TAC THENL [ASM_MESON_TAC[REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REQUEST_PREFIX]; ALL_TAC] THEN
  MP_TAC(SPECL [`lh_record_run [] xs`;`t:lh_tx#lh_item list#(lh_item list)list`;
    `op:lh_role`;`c:num`;`n:num`;`a:lh_term`;`b:lh_body`;`limit:num`;
    `lh_record_run [] l`;`ns:num list`] LH_BUILTIN_ISSUE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  UNDISCH_THEN `l = APPEND xs (CONS (t:lh_tx#lh_item list#(lh_item list)list) ys)` (K ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> REWRITE_TAC[MATCH_MP LH_QUOTIENT_UPDATE_AT (CONJ p q)])) THEN
  ASM_REWRITE_TAC[LH_QUOTIENT_TABLE]);;

let LH_QUOTIENT_ENTRIES_NEXT = prove
 (`!k:num->A->bool raw limit l t.
    let handler = lh_block_handler k (lh_combined_update k) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    lh_agrees (lh_vocab e) w (lh_advance k raw handler e w t)
    ==> lh_quotient_entries k w e /\
        lh_quotient_entries k (lh_advance k raw handler e w t) (lh_record_out e t)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_COMBINED_ENTRIES) THEN
    EXISTS_TAC `limit:num` THEN REWRITE_TAC[LH_TABLE_HISTORY] THEN
    ASM_MESON_TAC[LH_PREFIX_READY;LH_READY_PREFIX];
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_COMBINED_ENTRIES) o
        MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TABLE_HISTORY_STEP)) THEN
    REWRITE_TAC[LH_PREFIX_TABLE;LH_FOLD_APPEND;LH_PROGRAM_APPEND;LH_RECORD_RUN;LH_BUILD]]);;
