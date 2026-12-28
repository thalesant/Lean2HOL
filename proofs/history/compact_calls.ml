let LH_LEGAL_PEER_CALLS = new_definition
 `lh_legal_peer_calls (k:num->A->bool) y pub rho ps vs level peers us ans <=>
    let start = \j. lh_star k in
    !i xs ls ix x.
      let d = lh_row_values start xs in
      i < LENGTH vs /\ LENGTH xs = LENGTH ps /\ LENGTH ls = lh_width vs /\
      lh_walk_fields k y rho start (lh_shared ps vs level) (APPEND xs ls)
        (lh_row_values start (APPEND xs ls)) /\
      lh_walk_fields k y rho d (lh_indices (lh_spec (EL i vs))) ix (lh_row_values d ix) /\
      x IN lh_el k (lh_public_code k y rho d vs (i,ix))
      ==> lh_peer_call_at k pub rho peers us (APPEND xs ls) (i,ix) x = ans xs ls ((i,ix),x)`;;

let LH_PUBLISHED_CALLS = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows q roots bundles history limit.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    MEM (lh_peers n l peers tys rows) packs /\
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f) /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w b (\j. lh_star k) ps xs d /\ lh_index_domain k w b d wide z ==>
       lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z)
    ==> lh_legal_peer_calls k y pub r ps vs l peers (lh_formals n)
          (lh_common_answer k w e m b cap wide ps h vs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_LEGAL_PEER_CALLS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let e = `e:lh_item list` and a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let pack = [`n:num`;`l:lh_level`;`peers:num list`;`tys:((lh_entry list)#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] in
  let inputs = [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    e;`w:lh_symbol->A list->A`;a] @ tx in
  MP_TAC(ISPECL (inputs @ [`s:num->num`] @ pack @ [`q:lh_instance->num->num`;
    `roots:lh_family list`;`bundles:(lh_family list)list`;`i:num`;
    `history:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`]) LH_PUBLISHED_PEER) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MP_TAC o SPECL [`xs:A list`;`ls:A list`;`ix:A list`;`x:A`] o el 4 o CONJUNCTS)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[LH_PEER_CALL_AT; LH_FORMAL_KEY; LH_RUN_APPEND; LH_RUN_ARGS]]);;

let LH_COMPACT_CALLS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles y rho l limit level xs ls pub peers us.
    let start = \i. lh_star k in
    let d = lh_row_values start xs in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    let ans = lh_common_answer k w e m r cap wide ps h vs in
    lh_legal_peer_calls k y pub rho ps vs level peers us ans /\
    lh_elim (APPEND e (lh_permit rho (lh_headers m wide))) m rho cap wide h level /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    (!xs d z. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k w r d wide z ==>
       lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z) /\
    LENGTH xs = LENGTH ps /\
    lh_walk_fields k y rho start (lh_shared ps vs level) (APPEND xs ls)
      (lh_row_values start (APPEND xs ls))
    ==> !z x. D z /\ x IN lh_fiber sys z ==>
          lh_peer_call_at k pub rho peers us (APPEND xs ls) z x = ans xs ls (z,x)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let pack = ren @ [`y:lh_symbol->A list->A`;`rho:num->num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`level:lh_level`;`xs:A list`;`ls:A list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  use (ISPECL pack LH_SHARED_SOLUTION) THEN
  DISCH_THEN(fun th -> let facts = CONJUNCTS th in MAP_EVERY ASSUME_TAC [hd facts;el 1 facts] THEN
    LABEL_TAC "fibres" (el 2 facts)) THEN
  ABBREV_TAC `d = lh_row_values (\j:num. lh_star (k:num->A->bool)) xs` THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`i:num`;`ix:A list`;`x:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH (wide:lh_family list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_INDEX_DOMAIN; FST]; ALL_TAC] THEN
  use (ISPECL (args @ [`y:lh_symbol->A list->A`;`rho:num->num`]) LH_PACK_FIBRES) THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REMOVE_THEN "fibres" (MP_TAC o SPEC `i:num,ix:A list`) THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`i:num`;`xs:A list`;`ls:A list`;`ix:A list`;`x:A`] o
    GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_LEGAL_PEER_CALLS]) THEN
  REWRITE_TAC[ASSUME `lh_row_values (\j:num. lh_star (k:num->A->bool)) xs = d`] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> STRIP_ASSUME_TAC
      (MP (fst(EQ_IMP_RULE (SPEC `ix:A list` th))) p))) THEN ASM_MESON_TAC[LH_WALK_STACK];
    ASM_MESON_TAC[]]);;

let LH_COMPACT_RECURSION = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles y rho l limit level xs ls pub peers us.
    let start = \i. lh_star k in
    let d = lh_row_values start xs in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    let ans = lh_common_answer k w e m r cap wide ps h vs in
    lh_legal_peer_calls k y pub rho ps vs level peers us ans /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v pub /\
    lh_elim (APPEND e (lh_permit rho (lh_headers m wide))) m rho cap wide h level /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    (!xs d z. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k w r d wide z ==>
       lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z) /\
    LENGTH xs = LENGTH ps /\
    lh_walk_fields k y rho start (lh_shared ps vs level) (APPEND xs ls)
      (lh_row_values start (APPEND xs ls))
    ==> !s f. lh_applicable sys (s,f) ==>
       let z = lh_row_number k s and ys = lh_stored k ev d rows s f F in
       let ss = lh_row_shapes vs z in
       lh_stored k ev d rows s (ans xs ls o lh_input_at sys (s,f)) T =
        MAP (\n. lh_eval k pub rho (lh_row_values d (APPEND ls ys))
              (lh_recur_call us vs peers (LENGTH ss) n (EL n ss))) (lh_children ss)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let pack = ren @ [`y:lh_symbol->A list->A`;`rho:num->num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`level:lh_level`;`xs:A list`;`ls:A list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  use (ISPECL (pack @ [`pub:lh_symbol->A list->A`;`peers:num list`;`us:lh_level list`])
    LH_COMPACT_CALLS) THEN DISCH_THEN(LABEL_TAC "calls") THEN
  use (ISPECL pack LH_SHARED_SOLUTION) THEN
  DISCH_THEN(fun th -> let facts = CONJUNCTS th in MAP_EVERY ASSUME_TAC [hd facts;el 1 facts]) THEN
  ABBREV_TAC `d = lh_row_values (\j:num. lh_star (k:num->A->bool)) xs` THEN
  let apply th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `xs:A list` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  apply (ISPECL args LH_RESTORED_CONNECTED) THEN
  DISCH_THEN(LABEL_TAC "ports" o el 5 o CONJUNCTS) THEN
  apply (ISPECL args LH_RESTORED_OUTPUT) THEN DISCH_THEN(LABEL_TAC "output") THEN
  apply (ISPECL (args @ [`pub:lh_symbol->A list->A`;`rho:num->num`]) LH_METHOD_PACK_RECURSION) THEN
  DISCH_THEN(LABEL_TAC "row") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  SUBGOAL_THEN `lh_pcount vs = LENGTH (xs:A list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_CHECK_FAMILIES; LH_EXPANSION_PCOUNT]; ALL_TAC] THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  ABBREV_TAC `exp = APPEND e (lh_permit r (lh_headers m wide))` THEN
  ABBREV_TAC `pick = lh_pick_row e exp m r cap wide ps h vs` THEN
  ABBREV_TAC `rows = FST o lh_at_row vs pick` THEN
  ABBREV_TAC `result = SND o lh_at_row vs pick` THEN
  ABBREV_TAC `c = lh_descriptor_code (k:num->A->bool) w v e m r cap wide ps h vs d` THEN
  ABBREV_TAC `node = lh_compiled_node (k:num->A->bool) w e m r cap wide ps h vs d` THEN
  ABBREV_TAC `ev = lh_eval (k:num->A->bool) w r` THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_COMPACT_APPLICABLE]) THEN
  REMOVE_THEN "ports" (MP_TAC o SPEC `s:A`) THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "port" o el 4 o CONJUNCTS)] THEN
  REMOVE_THEN "output" (MP_TAC o SPECL [`s:A`;`f:A->A`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS)] THEN
  REMOVE_THEN "row" (MP_TAC o SPEC `lh_row_number (k:num->A->bool) s`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`s:A`;`f:A->A`;`ls:A list`;
    `lh_common_answer (k:num->A->bool) w e m r cap wide ps h vs xs ls o
       lh_input_at (lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node) (s,f)`;
    `peers:num list`;`us:lh_level list`;`\i:num. lh_star (k:num->A->bool)`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY REFL_TAC THEN TRY(CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC) THEN
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM; LH_COMPACT_RULES; LH_SHAPE_RULES; LH_INPUT_AT] THEN
  CONV_TAC SYM_CONV THEN REMOVE_THEN "calls" MATCH_MP_TAC THEN
  REMOVE_THEN "port" (MP_TAC o SPEC `p:A`) THEN ASM_MESON_TAC[]);;
