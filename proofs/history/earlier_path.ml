let LH_EARLIER_PATH = prove
 (`!k:num->A->bool raw next cap xs a ys fs w sigs m r bound ps h us qs d f js.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab (lh_record_run [] l)) (lh_prefix_table k raw handler l) w /\
    lh_same_keys (lh_record_run [] l) sigs /\ lh_prepared sigs /\
    lh_owner_at k w r ps d fs us qs old y a /\
    (!g. MEM g fs ==> lh_k52 sigs m r bound ps us qs g) /\
    MEM f fs /\ lh_q1 r h (lh_special ps us qs f) /\ lh_leval r h = 0 /\
    lh_index_spine k (lh_eval k w r) d (lh_indices (lh_special ps us qs f)) js
    ==> lh_to_prop k (lh_eval k w r d (lh_const_tm (lh_name f) us))
          (APPEND (MAP (lh_eval k w r d) qs) js)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OWNER_AT]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_PREFIX) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  ABBREV_TAC `b = lh_select_levels (lh_record_run [] xs) a (MAP (lh_leval r) us)` THEN
  SUBGOAL_THEN `lh_leval b (lh_height (HD fs)) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SPLIT) THEN
    ASM_MESON_TAC[LH_OWNER_HEIGHT]; ALL_TAC] THEN
  REWRITE_TAC[LH_EVAL] THEN
  ONCE_REWRITE_TAC
    [GSYM (ASSUME `list_of_seq (b:num->num) (LENGTH us) = MAP (lh_leval r) us`)] THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ROOT_TO_PROP) THEN
  MAP_EVERY EXISTS_TAC [`lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) xs`;
    `lh_record_run [] xs`;`lh_select_cap (lh_record_run [] xs) a`;`fs:lh_family list`;
    `ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;
    `APPEND (lh_record_run [] xs) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`;`u:num->A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_PREFIX_READY];
    EXPAND_TAC "b" THEN MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_ROOT) THEN
    MAP_EVERY EXISTS_TAC [`cap:num`;`ys:(lh_tx#lh_item list#(lh_item list)list)list`;
       `ks:lh_instance list`;`hits:lh_hit list`;`packs:lh_pack list`;`sigs:lh_item list`;
       `m:num`;`bound:num`;`ps:lh_entry list`;`qs:lh_term list`] THEN
    ASM_MESON_TAC[LH_PREPARED; LH_REGISTER];
    ASM_MESON_TAC[MEM_APPEND]; ASM_MESON_TAC[]]);;

let LH_HISTORY_PATH = prove
 (`!k:num->A->bool raw next cap l fs w sigs m r bound ps h us qs d f js.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let level = lh_leval r h in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab e) (lh_prefix_table k raw handler l) w /\
    lh_same_keys e sigs /\ lh_live k sigs w /\
    lh_fits k w r ps d /\ lh_copy_guards e sigs m r bound ps h (lh_nested fs us qs) /\
    MEM f fs /\ level = 0 /\
    lh_index_spine k (lh_eval k w r) d (lh_indices (lh_special ps us qs f)) js
    ==> lh_to_prop k (lh_eval k w r d (lh_const_tm (lh_name f) us))
          (APPEND (MAP (lh_eval k w r d) qs) js)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`lh_with_roots (k:num->A->bool) next`;
     `l:(lh_tx#lh_item list#(lh_item list)list)list`;`cap:num`;`w:lh_symbol->A list->A`;
     `sigs:lh_item list`;`m:num`;`r:num->num`;`bound:num`;`ps:lh_entry list`;`h:lh_level`;
     `fs:lh_family list`;`us:lh_level list`;`qs:lh_term list`;`d:num->A`] LH_SPECIALIZED_OWNER) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM LH_PREFIX_TABLE] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_PREFIX_READY]; STRIP_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_EARLIER_PATH) THEN
  MAP_EVERY EXISTS_TAC [`raw:lh_symbol->A`;`next:lh_item list->(lh_symbol->A list->A)->
    lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;`cap:num`;
    `xs:(lh_tx#lh_item list#(lh_item list)list)list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `ys:(lh_tx#lh_item list#(lh_item list)list)list`;`fs:lh_family list`;`sigs:lh_item list`;
    `m:num`;`bound:num`;`ps:lh_entry list`] THEN
  SUBST_ALL_TAC(ASSUME `l = APPEND xs (CONS (a:lh_tx#lh_item list#(lh_item list)list) ys)`) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_COPY_GUARDS]) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN ASM_MESON_TAC[LH_LIVE]);;

let LH_TYPED_COPY = prove
 (`!k:num->A->bool raw next cap l w m r bound gs keys hits wide vs packs out q roots bundles d z.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let y = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD gs) and h = lh_height (HD gs) and a = EL (FST z) vs in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab e) y w /\ lh_live k (APPEND e (lh_permit r (lh_headers m gs))) w /\
    lh_fits k w r ps d /\ lh_leval r h = 0 /\
    lh_install e m r bound gs keys hits wide vs packs out /\
    lh_renaming e m gs ps keys hits wide q roots bundles /\
    lh_index_domain k y r d wide z /\ LENGTH gs <= FST z
    ==> lh_to_prop k (lh_eval k w r d (lh_const_tm (lh_name (lh_owner a)) (lh_levels a)))
         (APPEND (MAP (lh_eval k w r d) (lh_fixed_args a)) (SND z))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) l`;
    `lh_record_run [] l`;`w:lh_symbol->A list->A`;`m:num`;`r:num->num`;`bound:num`;`gs:lh_family list`;
    `keys:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;
    `out:lh_item list`;`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `d:num->A`;`z:num#A list`] LH_CALL_SITE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_ADDRESS; PAIR_EQ] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_LIVE]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_PATH) THEN
  MAP_EVERY EXISTS_TAC [`raw:lh_symbol->A`;`next:lh_item list->(lh_symbol->A list->A)->
    lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;`cap:num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`fs:lh_family list`;
    `APPEND (lh_record_run [] l) (lh_permit r (lh_headers m gs))`;`m:num`;`bound:num`;
    `lh_pars (HD gs)`;`lh_height (HD gs)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_HEADER_PERSISTENCE THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_INSTALL]) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[LH_CHECK_FAMILIES]);;
