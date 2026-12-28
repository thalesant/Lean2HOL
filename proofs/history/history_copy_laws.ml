(* Identify the public sibling and check the index list in its actual
   temporary scope. The expanded index telescope has the same syntax. *)
let LH_CALL_SITE = prove
 (`!k:num->A->bool y e v m r bound gs keys hits wide vs packs out q roots bundles d z.
    let ps = lh_pars (HD gs) and h = lh_height (HD gs) in
    lh_prepared e /\ lh_agrees (lh_vocab e) y v /\
    lh_install e m r bound gs keys hits wide vs packs out /\
    lh_renaming e m gs ps keys hits wide q roots bundles /\
    lh_index_domain k y r d wide z /\ LENGTH gs <= FST z
    ==> ?fs us qs f. lh_address (EL (FST z) vs) = (us,qs,f) /\ MEM f fs /\
          lh_copy_guards e (APPEND e (lh_permit r (lh_headers m gs))) m r bound ps h
              (lh_nested fs us qs) /\
          lh_index_spine k (lh_eval k v r) d (lh_indices (lh_special ps us qs f)) (SND z)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  SUBGOAL_THEN `lh_index_domain (k:num->A->bool) v r d wide z` MP_TAC THENL
   [MATCH_MP_TAC LH_INDEX_RETURN THEN MAP_EVERY EXISTS_TAC
     [`e:lh_item list`;`y:lh_symbol->A list->A`;`m:num`;`bound:num`;`lh_pars (HD gs)`;
      `lh_height (HD gs)`] THEN ASM_MESON_TAC[LH_AGREES]; ALL_TAC] THEN
  REWRITE_TAC[LH_INDEX_DOMAIN] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`bound:num`;`gs:lh_family list`;
    `lh_pars (HD gs)`;`lh_height (HD gs)`;`keys:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`FST(z:num#A list)`] LH_COPY_MATCH) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_CHECK_FAMILIES]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:lh_family list` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`fs:lh_family list`;`us:lh_level list`;`qs:lh_term list`;`f:lh_family`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_EXPANSION]) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN ASM_MESON_TAC[];
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[LH_FRONT; PAIR_EQ] o MATCH_MP LH_EXPAND_FRONT) THEN
    ASM_MESON_TAC[]]);;

let LH_HISTORY_COPY_LAWS = prove
 (`!k:num->A->bool raw next cap l m r bound gs keys hits wide vs packs out q roots bundles xs d.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let y = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD gs) and h = lh_height (HD gs) in
    let v = lh_root_table k y e m r bound gs wide ps h vs in
    let w = lh_comparison_table k y e m r bound gs wide ps h vs keys q in
    let level = lh_leval r h in
    lh_prefix_ready k raw handler cap l /\
    (!j. LENGTH j < LENGTH l /\ lh_prefix_ready k raw handler cap j
         ==> lh_data_complete k (lh_prefix_table k raw handler j) (lh_record_run [] j)) /\
    lh_install e m r bound gs keys hits wide vs packs out /\
    lh_renaming e m gs ps keys hits wide q roots bundles /\
    lh_walk_fields k y r (\j. lh_star k) ps xs d /\ 0 < level
    ==> !z. lh_index_domain k y r d wide z /\ LENGTH gs <= FST z ==>
       ?a. lh_local_laws k level (lh_original_label k level r vs (FST z))
          (MAP (lh_eval k v r d) (lh_fixed_args (EL (FST z) vs))) (SND z)
          (lh_owner_meanings k w r d (EL (FST z) vs)) (lh_public_code k w r d vs z) a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  SUBGOAL_THEN `oc_sizes (k:num->A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PREFIX_READY]; ALL_TAC] THEN
  ABBREV_TAC `y = lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) l` THEN
  ABBREV_TAC `e = lh_record_run [] l` THEN
  let args = [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`bound:num`;`gs:lh_family list`;`keys:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  MP_TAC(ISPECL args LH_ROOT_LIVE) THEN
  MP_TAC(ISPECL (args @ [`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`]) LH_COMPARISON_LIVE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) y e m r bound gs wide (lh_pars (HD gs))
                  (lh_height (HD gs)) vs` THEN
  ABBREV_TAC `w = lh_comparison_table (k:num->A->bool) y e m r bound gs wide (lh_pars (HD gs))
                  (lh_height (HD gs)) vs keys q` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;`v:lh_symbol->A list->A`;
    `m:num`;`r:num->num`;`bound:num`;`gs:lh_family list`;`keys:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `d:num->A`;`z:num#A list`] LH_CALL_SITE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_ADDRESS; PAIR_EQ] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_LIVE]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[LH_OWNER_MEANINGS; LH_PUBLIC_CODE; LET_DEF; LET_END_DEF; LH_ORIGINAL_LABEL] THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_CALL) THEN
  MAP_EVERY EXISTS_TAC [`raw:lh_symbol->A`;`next:lh_item list->(lh_symbol->A list->A)->
    lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;`cap:num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`fs:lh_family list`;
    `APPEND e (lh_permit r (lh_headers m gs))`;`m:num`;`bound:num`;`lh_pars (HD gs)`] THEN
  EXPAND_TAC "e" THEN EXPAND_TAC "y" THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_AGREES_TRANS THEN EXISTS_TAC `v:lh_symbol->A list->A` THEN
    ASM_MESON_TAC[LH_AGREES; LH_VOCAB_APPEND; SUBSET];
    MATCH_MP_TAC LH_HEADER_PERSISTENCE THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_INSTALL]) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[LH_CHECK_FAMILIES];
    ASM_MESON_TAC[LH_PARAMS_AGREE; LH_BLOCK_CONTEXT; LH_LIVE]]);;
