(* Package the hypotheses already available at a prefix of the mixed
   induction. Nothing about a later transaction is required here. *)
let LH_PREFIX_READY = new_definition
 `lh_prefix_ready (k:num->A->bool) raw handler cap l <=>
    oc_sizes k /\ lh_program lh_catalog cap [] l /\
    lh_ax k raw handler [] (lh_initial k) l /\
    lh_remaining k raw handler [] (lh_initial k) l`;;

let LH_PREFIX_TABLE = new_definition
 `lh_prefix_table (k:num->A->bool) raw handler l =
    lh_build k raw handler [] (lh_initial k) l`;;

let LH_READY_PREFIX = prove
 (`!k:num->A->bool raw handler cap xs ys.
    lh_prefix_ready k raw handler cap (APPEND xs ys)
    ==> lh_prefix_ready k raw handler cap xs /\
        lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs)
          (lh_prefix_table k raw handler (APPEND xs ys))`,
  REWRITE_TAC[LH_PREFIX_READY; LH_PREFIX_TABLE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_PROGRAM_APPEND]; ASM_MESON_TAC[LH_FOLD_APPEND];
    ASM_MESON_TAC[LH_REMAINING_APPEND];
    ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_MIXED_PREFIX]]);;

let LH_SOURCES_PROGRAM = prove
 (`!l cap e. lh_program lh_catalog cap e l /\ lh_block_sources e ==>
              lh_block_sources (lh_record_run e l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_RECORD_RUN; LH_PROGRAM] THEN
  ASM_MESON_TAC[LH_SOURCES_EXTEND; LH_RECORD_STEP]);;

let LH_READY_LIVE = prove
 (`!k:num->A->bool raw handler cap l.
    lh_prefix_ready k raw handler cap l
    ==> lh_live k (lh_record_run [] l) (lh_prefix_table k raw handler l) /\
        lh_indexed (lh_record_run [] l) /\ lh_block_sources (lh_record_run [] l)`,
  REWRITE_TAC[LH_PREFIX_READY; LH_PREFIX_TABLE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`lh_catalog`;`cap:num`;`[]:lh_item list`;
    `lh_initial (k:num->A->bool)`] LH_MIXED_RUN) THEN
  ASM_REWRITE_TAC[LH_LIVE_EMPTY; LH_INDEXED; MEM] THEN
  ASM_MESON_TAC[LH_SOURCES_PROGRAM; LH_SOURCES_EMPTY]);;

let LH_AFTER_RECORD = prove
 (`!k:num->A->bool raw handler cap xs a ys w.
    let l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab (lh_record_run [] l)) (lh_prefix_table k raw handler l) w
    ==> lh_agrees (lh_vocab (lh_record_out old a)) (lh_advance k raw handler old y a) w`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `APPEND xs (CONS (a:lh_tx#lh_item list#(lh_item list)list) ys) =
                APPEND (APPEND xs [a]) ys` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_READY_PREFIX o
    PURE_REWRITE_RULE[ASSUME `APPEND xs (CONS (a:lh_tx#lh_item list#(lh_item list)list) ys) =
                          APPEND (APPEND xs [a]) ys`]) THEN
  REWRITE_TAC[LH_PREFIX_TABLE; LH_FOLD_APPEND; LH_PROGRAM_APPEND; LH_RECORD_RUN; LH_BUILD] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_PREFIX_TABLE; LH_FOLD_APPEND; LH_PROGRAM_APPEND;
    LH_RECORD_RUN; LH_BUILD]) THEN ASM_MESON_TAC[LH_RUN_RESTRICT; LH_AGREES_TRANS]);;
