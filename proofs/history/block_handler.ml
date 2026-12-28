(* The public handler is fixed before the raw postulates are chosen.
   On an inductive record the peer skeleton ignores its raw parameter. *)
let LH_BLOCK_HANDLER = new_definition
 `lh_block_handler (k:num->A->bool) next =
    lh_with_roots k (lh_with_ctors k (lh_with_peers k (\z. lh_bot k) next))`;;

let LH_BLOCK_HANDLER_AT = prove
 (`!k:num->A->bool raw next.
    lh_block_handler k next = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))`,
  REWRITE_TAC[LH_BLOCK_HANDLER] THEN MESON_TAC[LH_PEERS_RAW]);;

let LH_INDUCTIVE_RECORD = new_definition
 `lh_inductive_record (a:lh_tx#lh_item list#(lh_item list)list) <=>
    ?m fs ks hits wide vs packs. FST a = lh_inductives m fs ks hits wide vs packs`;;

let LH_HANDLER_OTHER = prove
 (`!k:num->A->bool next e w a. ~lh_inductive_record a
    ==> lh_block_handler k next e w a = next e w a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; LH_BLOCK_HANDLER;
    LH_WITH_ROOTS;LH_WITH_CTORS;LH_WITH_PEERS] THEN
  SUBGOAL_THEN `!m fs ks hits wide vs packs. ~(FST (a:lh_tx#lh_item list#(lh_item list)list)
       = lh_inductives m fs ks hits wide vs packs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_INDUCTIVE_RECORD];
    ASM_REWRITE_TAC[LH_ROOT_ENTRY;LH_CTOR_ENTRY;LH_FIELD_ENTRY;LH_PEER_ENTRY]]);;

let LH_INDUCTIVE_ADVANCE = prove
 (`!k:num->A->bool raw next limit l a.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e a /\
    lh_inductive_record a /\ lh_agrees (lh_vocab e) w (next e w a)
    ==> lh_realized_prefix k raw handler limit (APPEND l [a]) /\
        lh_extension_data k e w (lh_record_out e a) (lh_advance k raw handler e w a)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF; LH_REALIZED_PREFIX; LH_INDUCTIVE_RECORD] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A`
  and next = `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A` in
  MP_TAC(ISPECL [k;raw;next;`limit:num`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;
    `a:lh_tx#lh_item list#(lh_item list)list`;`m:num`;`fs:lh_family list`;`ks:lh_instance list`;
    `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF; GSYM (ISPECL [k;raw;next] LH_BLOCK_HANDLER_AT)] LH_BLOCK_FROM_PREFIXES)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_PREFIX_TABLE;LH_FOLD_APPEND;LH_BUILD;LH_PROGRAM_APPEND;LH_RECORD_RUN]) THEN
  REWRITE_TAC[LH_PREFIX_TABLE] THEN FIRST_ASSUM ACCEPT_TAC);;
