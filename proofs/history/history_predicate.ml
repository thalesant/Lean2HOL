let LH_HISTORY_PREDICATE_LAWS = prove
 (`!k:num->A->bool raw next cap l m r bound gs keys hits wide vs packs out q roots bundles xs d.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let y = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD gs) and h = lh_height (HD gs) in
    let v = lh_root_table k y e m r bound gs wide ps h vs in
    let w = lh_comparison_table k y e m r bound gs wide ps h vs keys q in
    let level = lh_leval r h in
    lh_prefix_ready k raw handler cap l /\
    lh_earlier_predicates k raw handler l /\
    lh_install e m r bound gs keys hits wide vs packs out /\
    lh_renaming e m gs ps keys hits wide q roots bundles /\
    lh_walk_fields k y r (\j. lh_star k) ps xs d /\ level = 0
    ==> !z. lh_index_domain k y r d wide z /\ LENGTH gs <= FST z ==>
       lh_local_predicate k (SND z)
          (lh_owner_meanings k w r d (EL (FST z) vs)) (lh_public_code k w r d vs z)`,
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
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_PREDICATE_CALL) THEN
  MAP_EVERY EXISTS_TAC [`raw:lh_symbol->A`;`next:lh_item list->(lh_symbol->A list->A)->
    lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;`cap:num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`fs:lh_family list`;`v:lh_symbol->A list->A`;
    `APPEND e (lh_permit r (lh_headers m gs))`;`m:num`;`bound:num`;`lh_pars (HD gs)`;`lh_height (HD gs)`] THEN
  EXPAND_TAC "e" THEN EXPAND_TAC "y" THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_AGREES_TRANS THEN EXISTS_TAC `v:lh_symbol->A list->A` THEN
    ASM_MESON_TAC[LH_AGREES; LH_VOCAB_APPEND; SUBSET];
    MATCH_MP_TAC LH_HEADER_PERSISTENCE THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_INSTALL]) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[LH_CHECK_FAMILIES];
    ASM_MESON_TAC[LH_PARAMS_AGREE; LH_BLOCK_CONTEXT; LH_LIVE]]);;

(* The local introductions and the reverse implication by earlier
   induction meet at the same comparison table. *)
let LH_HISTORY_PREDICATE = prove
 (`!k:num->A->bool raw next limit l m r cap fs ks hits wide vs packs out q roots bundles zs d.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\
    lh_earlier_predicates k raw handler l /\
    lh_observed_block k raw next l m r cap fs ks hits wide vs q d /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) (lh_pars (HD fs)) zs d /\ lh_leval r (lh_height (HD fs)) = 0
    ==> lh_predicate_at k w e m r cap fs ks wide vs q zs d`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_COPY_DATA)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  let k = `k:num->A->bool` and table =
    `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) l` in
  let args = [`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;
    `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;`zs:A list`;`d:num->A`] in
  MP_TAC(ISPECL ([k;`raw:lh_symbol->A`;`next:lh_item list->(lh_symbol->A list->A)->
    lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;`limit:num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`] @ args) LH_HISTORY_PREDICATE_LAWS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL ([k;table;`lh_record_run [] l`] @ args) LH_PREDICATE_TRANSFER) THEN
  REWRITE_TAC[LH_PREDICATE_AT; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
