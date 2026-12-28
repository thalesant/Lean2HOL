(* Both non-circular restoration theorems supply the same owner
   interface. Keep the value table arbitrary on new symbols. *)
let LH_SIMPLE_OWNER_LAWS = prove
 (`!k:num->A->bool raw next limit history m r cap fs ks hits wide vs packs out f y.
    let handler = lh_with_roots k next and e = lh_record_run [] history in
    let w = lh_prefix_table k raw handler history in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    lh_prefix_ready k raw handler limit history /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    (lh_leval r h = 0 ==> ks = []) /\ MEM f fs /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
    ==> lh_owner_laws k w y m r ps h f`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_OWNER_LAWS; LH_RESTORED_FIBRE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  COND_CASES_TAC THENL
   [(SUBGOAL_THEN `ks = []:lh_instance list` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    let args = [`k:num->A->bool`;`lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) history`;
      `lh_record_run [] history`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`] in
    let data = [`hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;
      `packs:lh_pack list`;`out:lh_item list`] in
    let walk = [`xs:A list`;`d:num->A`] in
    MP_TAC(ISPECL (args @ data @ walk) LH_PREDICATE_UNNESTED) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
    MP_TAC(ISPECL (args @ [`[]:lh_instance list`] @ data @
      [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] @ walk)
      LH_PREDICATE_EXPORT) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MEM_EXISTS_EL]) THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`;`js:A list`;`y:lh_symbol->A list->A`]) THEN
    ASM_REWRITE_TAC[LH_INDEX_DOMAIN; FST; SND]);
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_RENAMING_EXISTS o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
      `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
        lh_symbol->A list->A`;`limit:num`;`history:(lh_tx#lh_item list#(lh_item list)list)list`;
      `m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;
      `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;
      `out:lh_item list`;`q:lh_instance->num->num`;`roots:lh_family list`;
      `bundles:(lh_family list)list`;`xs:A list`;`d:num->A`] LH_POSITIVE_RESTORED) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; ARITH_RULE `0 < n <=> ~(n = 0)`] THEN
    DISCH_THEN(MP_TAC o SPECL [`f:lh_family`;`js:A list`;`y:lh_symbol->A list->A`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;

let LH_SIMPLE_CONSTRUCTOR = prove
 (`!k:num->A->bool raw next limit history m r cap fs ks hits wide vs packs out f j c qs ds js.
    let handler = lh_with_roots k next and e = lh_record_run [] history in
    let w = lh_prefix_table k raw handler history in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let op = lh_constructor k v m r h f j (lh_con c qs ds js) in
    let typ = lh_eval k v r (\i. lh_star k) (lh_con_type m f (lh_con c qs ds js)) in
    lh_prefix_ready k raw handler limit history /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    (lh_leval r h = 0 ==> ks = []) /\ MEM f fs /\
    j < LENGTH (lh_ctors f) /\ EL j (lh_ctors f) = lh_con c qs ds js
    ==> (?i. typ IN lh_class k i) /\ op IN lh_el k typ /\
        (!xs u ys p.
          lh_walk_fields k v r (\i. lh_star k) qs xs u /\
          lh_walk_fields k v r u ds ys p ==>
          let a = lh_eval k v r p (lh_result_term m f ds js) in
          lh_run_args k op (APPEND xs ys) = lh_make k (lh_leval r h) a j ys /\
          lh_make k (lh_leval r h) a j ys IN lh_el k a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  let k = `k:num->A->bool` and e = `lh_record_run [] history`
  and w = `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) history`
  and v = `lh_root_table (k:num->A->bool) (lh_prefix_table k raw (lh_with_roots k next) history)
      (lh_record_run [] history) m r cap fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs` in
  let block = [`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;
      `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;
      `out:lh_item list`] in
  MP_TAC(ISPECL ([k;w;e] @ block) LH_ROOT_LIVE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o CONJUNCT2 o REWRITE_RULE[LH_LIVE] o CONJUNCT1)) THEN
  MP_TAC(ISPECL ([k;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
        lh_symbol->A list->A`;`limit:num`;`history:(lh_tx#lh_item list#(lh_item list)list)list`]
        @ block @ [`f:lh_family`;v]) LH_SIMPLE_OWNER_LAWS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_AGREES_REFL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [k;w;v;e;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `lh_pars (HD fs)`;`lh_height (HD fs)`;`f:lh_family`;`j:num`;`c:num`;
    `qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`] LH_CONSTRUCTOR_TERMINAL) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[]);;
