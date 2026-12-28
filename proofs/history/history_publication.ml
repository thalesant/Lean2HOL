(* Instantiate restoration from the actual predecessor. No observer,
   earlier predicate case or continuation agreement is supplied by the caller. *)
let LH_INSTALLED_PREDICATES = prove
 (`!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs.
    lh_history_inv k raw limit history e w /\ FST a = lh_inductives m fs ks hits wide vs packs
    ==> lh_predicate_complete k w e /\
        lh_block_restored k w e a m fs ks hits wide vs /\
        lh_agrees (lh_vocab e) w (lh_combined_update k e w a)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP LH_HISTORY_INV_ELIM) ASSUME_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;CONJ_TAC] THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_CONCRETE_HANDLER;LH_BLOCK_HANDLER;LH_REALIZED_PREFIX]) THEN
    REWRITE_TAC[LH_CONCRETE_HANDLER;LH_BLOCK_HANDLER] THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
      `lh_with_ctors k (lh_with_peers k (\z. lh_bot k) (lh_combined_update (k:num->A->bool)))`;
      `limit:num`;`history:(lh_tx#lh_item list#(lh_item list)list)list`;
      `a:lh_tx#lh_item list#(lh_item list)list`;`m:num`;`fs:lh_family list`;`ks:lh_instance list`;
      `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`]
      (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_RESTORED)) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LH_COMBINED_UPDATE;LH_PRIMITIVE_UPDATE;LH_ROLE_UPDATE] THEN
    ASM_REWRITE_TAC[distinctness "lh_tx";LH_AGREES]]);;

let LH_HISTORY_GROUP = prove
 (`!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs.
    let pub = lh_advance k raw (lh_concrete_handler k) e w a and env = lh_record_out e a in
    lh_history_inv k raw limit history e w /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs
    ==> lh_history_inv k raw limit (APPEND history [a]) env pub /\
        lh_extension_data k e w env pub /\ lh_live k env pub /\
        lh_indexed env /\ lh_same_keys e env /\ lh_ctor_data k pub env /\ lh_prior_uses k pub env /\
        (!caller n r cap. lh_agrees (lh_vocab env) pub caller ==>
          lh_installed_nodes k caller env env n r cap /\ lh_installed_peers k caller env n r cap)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun p -> STRIP_ASSUME_TAC p THEN
    STRIP_ASSUME_TAC(MATCH_MP LH_INSTALLED_PREDICATES (CONJ (CONJUNCT1 p) (el 2 (CONJUNCTS p)))) THEN
    STRIP_ASSUME_TAC(MATCH_MP LH_HISTORY_INV_ELIM (CONJUNCT1 p))) THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A` and next = `lh_combined_update (k:num->A->bool)` in
  CONJ_TAC THENL
   [MP_TAC(ISPECL [k;raw;`limit:num`] LH_CONCRETE_PRESERVATION) THEN
    REWRITE_TAC[LH_PRESERVES_HISTORY;LET_DEF;LET_END_DEF] THEN
    DISCH_THEN(MP_TAC o SPECL [`history:(lh_tx#lh_item list#(lh_item list)list)list`;
     `e:lh_item list`;`w:lh_symbol->A list->A`;`a:lh_tx#lh_item list#(lh_item list)list`]
      o CONJUNCT2 o C MATCH_MP (ASSUME `oc_sizes (k:num->A->bool)`)) THEN
    ASM_REWRITE_TAC[LH_RAW_TEST;distinctness "lh_tx"] THEN MESON_TAC[];
    MP_TAC(ISPECL [k;raw;next;`e:lh_item list`;`w:lh_symbol->A list->A`;
      `a:lh_tx#lh_item list#(lh_item list)list`;`m:num`;`fs:lh_family list`;`ks:lh_instance list`;
      `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;
      `history:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`] LH_PUBLISH_RESTORED) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;LH_CONCRETE_HANDLER;ISPECL [k;raw;next] LH_BLOCK_HANDLER_AT] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]]);;

let LH_HISTORY_CONSTRUCTOR_OUTPUT = prove
 (`!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s.
    let r = lh_select_levels e a (list_of_seq s m) and cap = lh_select_cap e a in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    lh_history_inv k raw limit history e w /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_backs e a s
    ==> lh_install e m r cap fs ks hits wide vs packs (APPEND e (FST (SND a))) /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
        ?q roots bundles.
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k w r d wide z ==>
       lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z) /\
    !xs d. lh_walk_fields k w r (\j. lh_star k) ps xs d ==>
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    !shape f. lh_applicable sys (shape,f) ==>
          let z = lh_shape_index k ev d (lh_row_index vs) result shape in
          let j = lh_row_number k shape and ys = lh_stored k ev d rows shape f F in
          let view = EL (lh_row_index vs j) vs in
          let a = lh_run_args k (lh_eval k y r d
            (lh_call (lh_cname (lh_row_ctor vs j)) (lh_levels view) (lh_fixed_args view))) ys in
          a = lh_make k (lh_leval r h) (public z) (lh_row_tag vs j) ys /\
          D z /\ j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys /\
          lh_out sys (shape,f) = (z,a) /\ a IN lh_el k (public z)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun p -> STRIP_ASSUME_TAC p THEN
    STRIP_ASSUME_TAC(MATCH_MP LH_HISTORY_INV_ELIM (CONJUNCT1 p)) THEN
    STRIP_ASSUME_TAC(MATCH_MP LH_INSTALLED_PREDICATES (CONJ (CONJUNCT1 p) (el 1 (CONJUNCTS p))))) THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A` and next = `lh_combined_update (k:num->A->bool)` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let inputs = [k;raw;next;`e:lh_item list`;`w:lh_symbol->A list->A`;`a:lh_tx#lh_item list#(lh_item list)list`] @ tx in
  let hist = [`history:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`] in
  MP_TAC(ISPECL (inputs @ [`s:num->num`]) LH_BASE_TABLE) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC]] THEN
  FIRST_ASSUM(MP_TAC o SPEC `s:num->num` o GEN_REWRITE_RULE I [LH_BLOCK_RESTORED]) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:lh_instance->num->num`
      (X_CHOOSE_THEN `roots:lh_family list` (X_CHOOSE_THEN `bundles:(lh_family list)list` STRIP_ASSUME_TAC))))] THEN
  let more = [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  MAP_EVERY EXISTS_TAC more THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL ([k;raw;next;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `a:lh_tx#lh_item list#(lh_item list)list`] @ tx @ more @ [`xs:A list`;`d:num->A`;`s:num->num`] @ hist)
    LH_SELECTED_OUTPUT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];REWRITE_TAC[]]);;

let LH_HISTORY_IH_SECTIONS = prove
 (`!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s.
    let r = lh_select_levels e a (list_of_seq s m) and cap = lh_select_cap e a in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    lh_history_inv k raw limit history e w /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_backs e a s
    ==> ?q roots bundles.
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k w r d wide z ==>
       lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z) /\
    !xs d rho j. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ list_of_seq rho m = list_of_seq r m ==>
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    !z. z IN lh_row_range vs ==>
      let ss = lh_row_shapes vs z in
      let ts = lh_children ss in
      ?level. !s f ls.
      let ys = lh_stored k ev d rows s f F and t = lh_shape_target k ev d rows s in
      let q = lh_row_values d (APPEND ls ys) in
      let hyp = \l. lh_ih (LENGTH ls) (LENGTH ss + l) (EL l ts) (EL (EL l ts) ss) in
      lh_applicable sys (s,f) /\ lh_row_number k s = z /\
      LENGTH vs <= LENGTH ls /\
      (!p. p IN lh_shape_ports k ev d rows s ==>
        lh_motive_code k ls (t p) (f p) IN lh_class k j)
      ==> (!l ih. l < LENGTH ts /\ LENGTH ih = l ==>
            lh_eval k y rho (lh_row_values q ih) (hyp l) IN lh_class k (level l)) /\
          (!a. (!p. p IN lh_shape_ports k ev d rows s ==>
                  a p IN lh_el k (lh_motive_code k ls (t p) (f p))) ==>
             let hs = lh_stored k ev d rows s a T in
             LENGTH hs = LENGTH ts /\
             lh_walk_fields k y rho q
               (list_of_seq (\l. lh_assume (hyp l)) (LENGTH ts))
               hs (lh_row_values q hs))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun p -> STRIP_ASSUME_TAC(MATCH_MP LH_HISTORY_INV_ELIM (CONJUNCT1 p)) THEN
    MP_TAC(MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_CONSTRUCTOR_OUTPUT) p)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `q:lh_instance->num->num` (X_CHOOSE_THEN `roots:lh_family list`
      (X_CHOOSE_THEN `bundles:(lh_family list)list` STRIP_ASSUME_TAC))))) THEN
  let more = [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  MAP_EVERY EXISTS_TAC more THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL ([`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `lh_select_levels e a (list_of_seq s m)`;`lh_select_cap e a`;`fs:lh_family list`;`ks:lh_instance list`;
    `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;
    `APPEND (e:lh_item list) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`] @ more @
    [`xs:A list`;`d:num->A`;
     `lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update (k:num->A->bool)))) e w a`;
     `rho:num->num`;`j:num`]) LH_PACK_SECTIONS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];REWRITE_TAC[]]);;
