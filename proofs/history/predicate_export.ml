let LH_PREDICATE_EXPORT = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let sys = lh_truth_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result in
    let D = lh_index_domain k w r d wide in
    let pub = lh_public_code k u r d vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_leval r h = 0 /\
    (!z. z IN lh_generated sys <=>
             ?j ys. j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys) /\
    (!z. D z ==> pub z = lh_prp k (z IN lh_generated sys))
    ==> !i js y. i < LENGTH fs /\ lh_index_domain k w r d fs (i,js) /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
        ==> lh_local_predicate k js (lh_ctor_meanings k y r d (EL i fs))
             (lh_run_args k (y (lh_global (lh_name (EL i fs)) (list_of_seq r m)) []) (APPEND xs js))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`;`js:A list`;`y:lh_symbol->A list->A`] THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL (params @ [`i:num`;`js:A list`;`y:lh_symbol->A list->A`]) LH_LATER_AT) THEN
  MP_TAC(ISPECL (params @ [`i:num`;`y:lh_symbol->A list->A`]) LH_LATER_MEANINGS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_WIDE_ORDER) THEN
  FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
    STRIP_ASSUME_TAC(MATCH_MP LH_ROOT_FRONT (CONJ a b)))) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`u:lh_symbol->A list->A`;`r:num->num`;
    `d:num->A`;`wide:lh_family list`;`vs:lh_view list`;`i:num`;`js:A list`;
    `lh_public_code (k:num->A->bool) u r d vs (i,js)`] LH_PREDICATE_ROWS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> MATCH_MP_TAC (snd(EQ_IMP_RULE th))) THEN
  FIRST_ASSUM(fun th -> MP_TAC (MATCH_MP th
    (ASSUME `lh_index_domain (k:num->A->bool) w r d wide (i,js)`))) THEN ASM_REWRITE_TAC[]);;
