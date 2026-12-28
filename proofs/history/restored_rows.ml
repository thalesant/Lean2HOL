let LH_RESTORED_ROWS = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows history limit.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    MEM (lh_peers n l peers tys rows) packs /\
    lh_block_restored k w e a m fs ks hits wide vs
    ==> ?q roots bundles.
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f) /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w b (\j. lh_star k) ps xs d /\ lh_index_domain k w b d wide z ==>
       lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z)
    /\
    (!j. j < LENGTH (lh_rows vs) ==>
      let t = lh_row_body (lh_formals n) vs peers j in
      lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs j))) t /\
      lh_uscope n t /\ lh_reads (lh_vocab (lh_record_out e a)) (lh_from_list (list_of_seq r n)) t) /\
    !xs ls. let start = \j. lh_star k in
        LENGTH xs = LENGTH ps /\
        lh_walk_fields k y r start (lh_shared ps vs l) (APPEND xs ls) (lh_row_values start (APPEND xs ls))
        ==> let d = lh_row_values start xs in
            let exp = APPEND e (lh_permit b (lh_headers m wide)) in
            let pick = lh_pick_row e exp m b cap wide ps h vs and ev = lh_eval k w b in
            let slots = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
            let node = lh_compiled_node k w e m b cap wide ps h vs d in
            let sys = lh_compact_rules k ev d (lh_row_range vs) slots (lh_row_index vs) result node in
            let D = lh_index_domain k w b d wide in
            let goal = \w. lh_el k (lh_motive_code k ls (FST w) (SND w)) in
            let act = lh_run_method k ev d slots (\z. EL (LENGTH vs + z) ls) in
            let ans = lh_common_answer k w e m b cap wide ps h vs in
            lh_methods sys goal act /\ lh_compatible sys goal act /\
            lh_solves sys goal act (ans xs ls) /\
            (!q x. D q /\ x IN lh_fiber sys q ==>
              lh_peer_call_at k pub r peers (lh_formals n) (APPEND xs ls) q x = ans xs ls (q,x)) /\
            (!s f. lh_applicable sys (s,f) ==>
              let z = lh_row_number k s and ys = lh_stored k ev d slots s f F in
              let ss = lh_row_shapes vs z and E = lh_eval k pub r (lh_row_values d (APPEND ls ys)) in
              let q = FST (lh_out sys (s,f)) and x = SND (lh_out sys (s,f)) in
              z IN lh_row_range vs /\ LENGTH ss = LENGTH ys /\ D q /\ x IN lh_fiber sys q /\
              lh_written_at k tab b d wide vs q z ys /\
              lh_stored k ev d slots s (ans xs ls o lh_input_at sys (s,f)) T =
                MAP (\j. E (lh_recur_call (lh_formals n) vs peers (LENGTH ss) j (EL j ss))) (lh_children ss) /\
              lh_peer_call_at k pub r peers (lh_formals n) (APPEND xs ls) q x =
                E (lh_row_body (lh_formals n) vs peers z))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let e = `e:lh_item list` and a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let pack = [`n:num`;`l:lh_level`;`peers:num list`;`tys:((lh_entry list)#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] in
  let inputs = [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    e;`w:lh_symbol->A list->A`;a] @ tx in
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun pr -> STRIP_ASSUME_TAC
    (MATCH_MP LH_INSTALL_SPLIT (MATCH_MP LH_BACKED_INSTALL (CONJ th pr))))) THEN
  SUBGOAL_THEN `m <= n:num` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM ALL_MEM]) THEN
    DISCH_THEN(MP_TAC o SPEC `lh_peers n l peers tys rows`) THEN
    ASM_REWRITE_TAC[LH_PACK_OK] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [e;a;`s:num->num`;`m:num`;`n:num`] LH_SELECT_RESTRICT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  let r = `lh_select_levels e a (list_of_seq s n)` in
  FIRST_ASSUM(MP_TAC o SPEC r o GEN_REWRITE_RULE I [LH_BLOCK_RESTORED]) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:lh_instance->num->num`
      (X_CHOOSE_THEN `roots:lh_family list` (X_CHOOSE_THEN `bundles:(lh_family list)list` STRIP_ASSUME_TAC))))] THEN
  let more = [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  MAP_EVERY EXISTS_TAC more THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL ([e;a;r] @ tx @ pack @ [`j:num`]) LH_BACKED_ROW_SUPPORT) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_LIVE]; REWRITE_TAC[]];
    MP_TAC(ISPECL (inputs @ [`s:num->num`] @ pack @ more @
      [`history:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`]) LH_PUBLISHED_ROWS) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
