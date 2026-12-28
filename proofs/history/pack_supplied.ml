let LH_PACK_SUPPLIED = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles y l limit env n g bound z us args.
    let E = lh_eval k y g z and rho = lh_leval g o lh_actuals us in
    let xs = MAP E args in
    let d = lh_row_values (\j. lh_star k) xs in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    lh_root_operations k w v y m r fs ps h
    /\ ~MEM lh_templates env /\ lh_ctor_data k y env /\
    lh_includes e env /\ MEM (lh_block m fs (lh_nonrec fs vs)) env
    ==> !i j tag vs' qs ys js t.
        let a = EL i vs and con = lh_row_ctor vs j in
        lh_row_at vs i j tag /\
        ALL2 lh_lequiv vs' (MAP (lh_lsub (lh_actuals us)) (lh_levels a)) /\
        MAP E qs = MAP E (MAP (lh_open_many args o lh_inst (lh_actuals us)) (lh_fixed_args a)) /\
        LENGTH ys = LENGTH (lh_fields con) /\
        lh_supplied_prefix k y env n g bound z (lh_cname con) vs' (APPEND qs ys) t /\
        MAP E js = MAP E (MAP (lh_open_many (APPEND args ys) o lh_inst (lh_actuals us)) (lh_results con))
        ==> (lh_k_guard vs a con ==>
              E (lh_call (lh_name (lh_owner a)) vs' (APPEND qs js)) IN lh_class k 0) /\
            ?s f. lh_applicable sys (s,f) /\ lh_row_number k s = j /\
                  lh_out sys (s,f) = ((i,MAP E js),E (lh_call (lh_cname con) vs' (APPEND qs ys))) /\
                  lh_stored k ev d rows s f F = MAP E ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `xs = MAP (lh_eval (k:num->A->bool) y g z) args` THEN
  ABBREV_TAC `d = lh_row_values (\j:num. lh_star (k:num->A->bool)) xs` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`;`y:lh_symbol->A list->A`;`lh_leval g o lh_actuals us`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`] LH_PACK_REALIZE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "realize")] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_ROW_AT]) THEN
  REMOVE_THEN "realize" (MP_TAC o SPEC `j:num`) THEN
  REWRITE_TAC[LH_ROW_RANGE; IN_ELIM_THM; LH_ROW_INDEX; LH_ROW_TAG;
    ASSUME `EL j (lh_rows vs) = i,tag`; FST; SND] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `lh_pars (HD fs)`;`lh_height (HD fs)`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`EL i (vs:lh_view list)`;`env:lh_item list`] LH_SUPPLY_LAYOUT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC MEM_EL THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_WALK_STACK) THEN
  EXPAND_TAC "d" THEN EXPAND_TAC "xs" THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SUPPLIED_RULE) THEN
  MAP_EVERY EXISTS_TAC [`env:lh_item list`;`n:num`;`bound:num`;`us:lh_level list`;`t:lh_term`;`m:num`;
    `lh_pars (HD fs)`;`tag:num`;`r:num->num`;`lh_height (HD fs)`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_MESON_TAC[LENGTH_MAP]);;
