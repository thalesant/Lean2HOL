(* The induction statement ranges over every checked installation on the
   current prefix. Its own conclusion remains restricted to positive sorts. *)
let LH_DATA_COMPLETE = new_definition
 `lh_data_complete (k:num->A->bool) y old <=>
    !n b cap fs keys hits wide vs packs out.
      lh_install old n b cap fs keys hits wide vs packs out
      ==> lh_data_at k y old n b cap fs wide vs`;;

let LH_EARLIER_DATA = prove
 (`!k:num->A->bool raw next cap xs a ys fs v w sigs m r bound ps h us qs d f js.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let level = lh_leval r h in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab (lh_record_run [] l)) (lh_prefix_table k raw handler l) w /\
    lh_same_keys (lh_record_run [] l) sigs /\ lh_prepared sigs /\ lh_agrees (lh_vocab sigs) v w /\
    lh_data_complete k y old /\ lh_owner_at k v r ps d fs us qs old y a /\
    (!g. MEM g fs ==> lh_k52 sigs m r bound ps us qs g) /\
    MEM f fs /\ lh_q1 r h (lh_special ps us qs f) /\ 0 < level /\
    lh_index_spine k (lh_eval k v r) d (lh_indices (lh_special ps us qs f)) js
    ==> ?t. lh_local_laws k level (lh_family k (lh_name f) (MAP (lh_leval r) us) 0 level)
          (MAP (lh_eval k v r d) qs) js
          (lh_ctor_meanings k w (lh_leval r o lh_actuals us) (lh_eval k w r d o lh_feed lh_var qs) f)
          (lh_run_args k (lh_eval k w r d (lh_call (lh_name f) us qs)) js) t`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OWNER_AT]) THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_DATA_CALL) THEN
  MAP_EVERY EXISTS_TAC [`lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) xs`;
    `lh_record_run [] xs`;`lh_select_levels (lh_record_run [] xs) a (MAP (lh_leval r) us)`;
    `lh_select_cap (lh_record_run [] xs) a`;`fs:lh_family list`;`wide:lh_family list`;
    `vs:lh_view list`;`sigs:lh_item list`;`m:num`;`bound:num`;`ps:lh_entry list`;`u:num->A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_DATA_COMPLETE];
    ASM_MESON_TAC[LH_INSTALL_SPLIT];
    MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_ROOT) THEN
    MAP_EVERY EXISTS_TAC [`cap:num`;`ys:(lh_tx#lh_item list#(lh_item list)list)list`;
       `ks:lh_instance list`;`hits:lh_hit list`;`packs:lh_pack list`;`sigs:lh_item list`;
       `m:num`;`bound:num`;`ps:lh_entry list`;`qs:lh_term list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_PREPARED; LH_REGISTER];
    ASM_MESON_TAC[MEM_APPEND]; ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

let LH_HISTORY_CALL = prove
 (`!k:num->A->bool raw next cap l fs v w sigs m r bound ps h us qs d f js.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let level = lh_leval r h in
    lh_prefix_ready k raw handler cap l /\
    (!xs. LENGTH xs < LENGTH l /\ lh_prefix_ready k raw handler cap xs
          ==> lh_data_complete k (lh_prefix_table k raw handler xs) (lh_record_run [] xs)) /\
    lh_agrees (lh_vocab e) (lh_prefix_table k raw handler l) w /\
    lh_same_keys e sigs /\ lh_live k sigs v /\ lh_agrees (lh_vocab sigs) v w /\
    lh_agrees (lh_vocab e) (lh_prefix_table k raw handler l) v /\
    lh_fits k v r ps d /\ lh_copy_guards e sigs m r bound ps h (lh_nested fs us qs) /\
    MEM f fs /\ 0 < level /\
    lh_index_spine k (lh_eval k v r) d (lh_indices (lh_special ps us qs f)) js
    ==> ?t. lh_local_laws k level (lh_family k (lh_name f) (MAP (lh_leval r) us) 0 level)
          (MAP (lh_eval k v r d) qs) js
          (lh_ctor_meanings k w (lh_leval r o lh_actuals us) (lh_eval k w r d o lh_feed lh_var qs) f)
          (lh_run_args k (lh_eval k w r d (lh_call (lh_name f) us qs)) js) t`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`lh_with_roots (k:num->A->bool) next`;
     `l:(lh_tx#lh_item list#(lh_item list)list)list`;`cap:num`;`v:lh_symbol->A list->A`;
     `sigs:lh_item list`;`m:num`;`r:num->num`;`bound:num`;`ps:lh_entry list`;`h:lh_level`;
     `fs:lh_family list`;`us:lh_level list`;`qs:lh_term list`;`d:num->A`] LH_SPECIALIZED_OWNER) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM LH_PREFIX_TABLE] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_PREFIX_READY]; STRIP_TAC] THEN
  SUBGOAL_THEN `lh_data_complete (k:num->A->bool) (lh_prefix_table k raw (lh_with_roots k next) xs)
                    (lh_record_run [] xs)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN CONJ_TAC THENL
     [ARITH_TAC; ASM_MESON_TAC[LH_READY_PREFIX]]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_EARLIER_DATA) THEN
  MAP_EVERY EXISTS_TAC [`raw:lh_symbol->A`;`next:lh_item list->(lh_symbol->A list->A)->
    lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;`cap:num`;
    `xs:(lh_tx#lh_item list#(lh_item list)list)list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `ys:(lh_tx#lh_item list#(lh_item list)list)list`;`fs:lh_family list`;`sigs:lh_item list`;
    `m:num`;`bound:num`;`ps:lh_entry list`] THEN
  SUBST_ALL_TAC(ASSUME `l = APPEND xs (CONS (a:lh_tx#lh_item list#(lh_item list)list) ys)`) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_COPY_GUARDS]) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN ASM_MESON_TAC[LH_LIVE]);;
