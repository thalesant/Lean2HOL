let LH_PUBLISHED_PEER = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows q roots bundles i history limit.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    let ans = lh_common_answer k w e m b cap wide ps h vs and start = \j. lh_star k in
    let op = lh_curried_peer k y r ps vs l i ans in
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    let key = lh_global (EL i peers) (list_of_seq r n) and pair = EL i tys in
    let t = lh_close (FST pair) (SND pair) in
    let ty = lh_eval k y r start (lh_peer_type ps vs l i) in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    MEM (lh_peers n l peers tys rows) packs /\
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f) /\
    i < LENGTH vs /\ lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w b (\j. lh_star k) ps xs d /\ lh_index_domain k w b d wide z ==>
       lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z)
    ==> pub key [] = op /\ op IN lh_el k ty /\
        ty = lh_eval k y r start t /\
        (!p. lh_meets k pub p (lh_value_req (EL i peers) (list_of_seq r n) t)) /\
        (!xs ls ix x.
          let d = lh_row_values start xs in
          LENGTH xs = LENGTH ps /\ LENGTH ls = lh_width vs /\
          lh_walk_fields k y r start (lh_shared ps vs l) (APPEND xs ls)
            (lh_row_values start (APPEND xs ls)) /\
          lh_walk_fields k y r d (lh_indices (lh_spec (EL i vs))) ix (lh_row_values d ix) /\
          x IN lh_el k (lh_public_code k y r d vs (i,ix))
          ==> lh_run_args k (pub key []) (APPEND (APPEND xs ls) (APPEND ix [x])) =
              ans xs ls ((i,ix),x))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let e = `e:lh_item list` and a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let pack = [`n:num`;`l:lh_level`;`peers:num list`;`tys:((lh_entry list)#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] in
  let inputs = [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    e;`w:lh_symbol->A list->A`;a] @ tx in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  use (ISPECL (inputs @ [`s:num->num`] @ pack) LH_PACK_SKELETON) THEN
  use (ISPECL (inputs @ [`s:num->num`] @ pack) LH_PEER_PUBLICATION) THEN
  use (ISPECL (inputs @ [`s:num->num`] @ pack @ [`q:lh_instance->num->num`;
    `roots:lh_family list`;`bundles:(lh_family list)list`;`i:num`;
    `history:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`]) LH_SELECTED_PEER) THEN
  ABBREV_TAC `r = lh_select_levels e a (list_of_seq s n)` THEN
  ABBREV_TAC `cap = lh_select_cap e a` THEN
  ABBREV_TAC `y = lh_advance (k:num->A->bool) raw (lh_with_roots k (lh_with_ctors k next)) e w a` THEN
  ABBREV_TAC `pub = lh_advance (k:num->A->bool) raw
    (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a` THEN
  FIRST_ASSUM(fun th -> let a = MP (SPEC `i:num` th) (ASSUME `i < LENGTH (vs:lh_view list)`) in
    if is_eq(concl a) then ASSUME_TAC a else failwith "value") THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`pub:lh_symbol->A list->A`;
    `APPEND e (lh_permit r (lh_skeleton m fs vs))`;`n:num`;`r:num->num`;`cap:num`;
    `lh_pars (HD fs)`;`vs:lh_view list`;`l:lh_level`;`i:num`;
    `EL i (tys:(lh_entry list#lh_term)list)`;`EL i (peers:num list)`] LH_STORED_PEER_VALUE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
    STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && vfree_in `pub:lh_symbol->A list->A` (lhand(concl th))
      then REWRITE_TAC[th] else failwith "value") THEN FIRST_ASSUM ACCEPT_TAC]);;

let LH_PUBLISHED_PACK = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows q roots bundles history limit.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    let gen = APPEND out (lh_permit r (lh_generated_sigs n ps vs l peers)) in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    MEM (lh_peers n l peers tys rows) packs /\
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f) /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w b (\j. lh_star k) ps xs d /\ lh_index_domain k w b d wide z ==>
       lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z)
    ==> lh_live k gen pub /\
        (!j i c t ss rhs d.
          j < LENGTH (lh_rows vs) /\ EL j rows = (i,c,t,ss,rhs) /\
          lh_fits k pub r (APPEND (lh_shared ps vs l)
            (lh_tren (\a. lh_width vs + a) (lh_fields (lh_row_ctor vs j)))) d
          ==> t = j /\ lh_eval k pub r d (lh_row_body (lh_formals n) vs peers j) =
                      lh_eval k pub r d rhs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let e = `e:lh_item list` and a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let pack = [`n:num`;`l:lh_level`;`peers:num list`;`tys:((lh_entry list)#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] in
  let inputs = [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    e;`w:lh_symbol->A list->A`;a] @ tx in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  use (ISPECL (inputs @ [`s:num->num`] @ pack) LH_PACK_SKELETON) THEN
  use (ISPECL (inputs @ [`s:num->num`] @ pack) LH_PEER_PUBLICATION) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p ->
    STRIP_ASSUME_TAC (MATCH_MP LH_INSTALL_SPLIT (MATCH_MP LH_BACKED_INSTALL (CONJ th p))))) THEN
  SUBGOAL_THEN `!i. i < LENGTH vs ==>
    (lh_advance (k:num->A->bool) raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a)
      (lh_global (EL i peers) (list_of_seq (lh_select_levels e a (list_of_seq s n)) n)) [] IN
     lh_el k (lh_eval k (lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a)
       (lh_select_levels e a (list_of_seq s n)) (\j. lh_star k) (lh_peer_type (lh_pars (HD fs)) vs l i))`
    ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL (inputs @ [`s:num->num`] @ pack @ [`q:lh_instance->num->num`;
      `roots:lh_family list`;`bundles:(lh_family list)list`;`i:num`;
      `history:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`]) LH_PUBLISHED_PEER) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> SUBST1_TAC(CONJUNCT1 th) THEN ACCEPT_TAC(el 1 (CONJUNCTS th)))]; ALL_TAC] THEN
  ABBREV_TAC `r = lh_select_levels e a (list_of_seq s n)` THEN
  ABBREV_TAC `cap = lh_select_cap e a` THEN
  ABBREV_TAC `y = lh_advance (k:num->A->bool) raw (lh_with_roots k (lh_with_ctors k next)) e w a` THEN
  ABBREV_TAC `pub = lh_advance (k:num->A->bool) raw
    (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a` THEN
  MP_TAC(SPECL [e;`m:num`;`r:num->num`;`fs:lh_family list`;`vs:lh_view list`] LH_SKELETON_KEYS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[LH_CHECK_FAMILIES]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  let out = `APPEND e (lh_permit r (lh_skeleton m fs vs))` in
  use (ISPECL ([`k:num->A->bool`;`y:lh_symbol->A list->A`;`pub:lh_symbol->A list->A`;
    out;`APPEND e (lh_permit r (lh_headers m wide))`;`m:num`;`r:num->num`;`cap:num`;
    `lh_pars (HD fs)`;`lh_height (HD fs)`;`wide:lh_family list`;`vs:lh_view list`] @ pack)
     LH_GENERATED_LIVE) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REPEAT GEN_TAC THEN STRIP_TAC] THEN
  MATCH_MP_TAC LH_STORED_ROW_VALUE THEN
  MAP_EVERY EXISTS_TAC
    [`APPEND (APPEND e (lh_permit r (lh_skeleton m fs vs)))
       (lh_permit r (lh_generated_sigs n (lh_pars (HD fs)) vs l peers))`;
     `cap:num`;`lh_pars (HD fs)`;`l:lh_level`;`i:num`;`c:num`;`ss:lh_shape list`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[LH_LIVE];
    FIRST_ASSUM(MP_TAC o SPEC `j:num` o el 5 o CONJUNCTS o MATCH_MP LH_PACK_ORDER) THEN
    ASM_REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC]);;
