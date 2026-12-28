let LH_SIMPLE_CODES = prove
 (`!k:num->A->bool raw next limit history m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let handler = lh_with_roots k next and e = lh_record_run [] history in
    let w = lh_prefix_table k raw handler history in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    lh_prefix_ready k raw handler limit history /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (lh_leval r h = 0 ==> ks = [])
    ==> !z. lh_index_domain k w r d wide z ==>
        lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A`
  and next = `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
        lh_symbol->A list->A` and l = `history:(lh_tx#lh_item list#(lh_item list)list)list` in
  let pre = [`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`] in
  let tail = [`hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;
    `packs:lh_pack list`;`out:lh_item list`;`q:lh_instance->num->num`;
    `roots:lh_family list`;`bundles:(lh_family list)list`;`xs:A list`;`d:num->A`] in
  ASM_CASES_TAC `lh_leval r (lh_height (HD fs)) = 0` THENL
   [SUBGOAL_THEN `ks = []:lh_instance list` SUBST_ALL_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_NO_COPIES) THEN
    MP_TAC(ISPECL ([k;`lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) history`;
      `lh_record_run [] history`] @ pre @ [`[]:lh_instance list`] @ tail) LH_RESTORE_PREDICATE) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [ASM_REWRITE_TAC[LH_INDEX_DOMAIN] THEN MESON_TAC[];
        MATCH_MP_TAC LH_EMPTY_PUBLIC THEN
        ASM_REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; LH_INDEX_DOMAIN] THEN MESON_TAC[]];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    MP_TAC(ISPECL ([k;raw;next;`limit:num`;l] @ pre @ [`ks:lh_instance list`] @ tail)
      LH_POSITIVE_RESTORED) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; ARITH_RULE `0 < n <=> ~(n = 0)`] THEN MESON_TAC[]]);;

let LH_SIMPLE_RESTORED = prove
 (`!k:num->A->bool raw next limit history a m fs ks hits wide vs packs.
    let handler = lh_with_roots k next and e = lh_record_run [] history in
    let w = lh_prefix_table k raw handler history in
    lh_prefix_ready k raw handler limit history /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    (!s. lh_backs e a s /\ lh_leval (lh_select_levels e a (list_of_seq s m)) (lh_height (HD fs)) = 0
         ==> ks = [])
    ==> lh_block_restored k w e a m fs ks hits wide vs`,
  REWRITE_TAC[LH_BLOCK_RESTORED; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:num->num` THEN DISCH_TAC THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A`
  and next = `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
        lh_symbol->A list->A` and l = `history:(lh_tx#lh_item list#(lh_item list)list)list`
  and a = `a:lh_tx#lh_item list#(lh_item list)list` and e = `lh_record_run [] history` in
  let b = `lh_select_levels (lh_record_run [] history) a (list_of_seq s m)` in
  MP_TAC(SPECL [e;a;`list_of_seq (s:num->num) m`] LH_SELECT_SUPPORTED) THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  MP_TAC(SPECL ([e;a;b] @ tx) LH_BACKED_INSTALL) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  let inputs = [k;raw;next;`limit:num`;l;`m:num`;b;`lh_select_cap (lh_record_run [] history) a`] @
    tl tx @ [`APPEND (lh_record_run [] history) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`] in
  SUBGOAL_THEN `lh_leval (lh_select_levels (lh_record_run [] history) a (list_of_seq s m))
    (lh_height (HD fs)) = 0 ==> ks = []:lh_instance list` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:lh_family` THEN DISCH_TAC THEN
    MP_TAC(ISPECL (inputs @ [`f:lh_family`;
      `lh_root_table (k:num->A->bool) (lh_prefix_table k raw (lh_with_roots k next) history)
        (lh_record_run [] history) m (lh_select_levels (lh_record_run [] history) a (list_of_seq s m))
        (lh_select_cap (lh_record_run [] history) a) fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs`])
      LH_SIMPLE_OWNER_LAWS) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; LH_AGREES_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_RENAMING_EXISTS o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
    let more = [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
    MAP_EVERY EXISTS_TAC more THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL (inputs @ more @ [`xs:A list`;`d:num->A`]) LH_SIMPLE_CODES) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;
