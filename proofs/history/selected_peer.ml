let LH_SELECTED_PEER = prove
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
    ==> lh_answer_law k y r ps vs l i ans /\
        lh_stored_sig ps vs l r cap (lh_derives out n r cap) i (EL i tys) /\
        (?j. ty IN lh_class k j) /\ op IN lh_el k ty /\
        (!xs ls ix x.
          let d = lh_row_values start xs in
          LENGTH xs = LENGTH ps /\ LENGTH ls = lh_width vs /\
          lh_walk_fields k y r start (lh_shared ps vs l) (APPEND xs ls)
            (lh_row_values start (APPEND xs ls)) /\
          lh_walk_fields k y r d (lh_indices (lh_spec (EL i vs))) ix (lh_row_values d ix) /\
          x IN lh_el k (lh_public_code k y r d vs (i,ix))
          ==> lh_run_args k op (APPEND (APPEND xs ls) (APPEND ix [x])) =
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
  use (SPECL [e;a;`s:num->num`;`m:num`;`n:num`] LH_SELECT_RESTRICT) THEN
  use (ISPECL (inputs @ [`lh_select_levels e a (list_of_seq s n)`]) LH_BASE_TABLE) THEN
  ABBREV_TAC `r = lh_select_levels e a (list_of_seq s n)` THEN
  ABBREV_TAC `b = lh_select_levels e a (list_of_seq r m)` THEN
  ABBREV_TAC `cap = lh_select_cap e a` THEN
  ABBREV_TAC `y = lh_advance (k:num->A->bool) raw (lh_with_roots k (lh_with_ctors k next)) e w a` THEN
  let k = `k:num->A->bool` and y = `y:lh_symbol->A list->A`
  and w = `w:lh_symbol->A list->A` and ps = `lh_pars (HD fs)` and h = `lh_height (HD fs)`
  and out = `APPEND e (lh_permit r (lh_skeleton m fs vs))` in
  let r = `r:num->num` and b = `b:num->num` and cap = `cap:num` in
  let n = `n:num` and l = `l:lh_level` and i = `i:num` and vs = `vs:lh_view list` in
  MP_TAC(ISPECL ([k;y;out;`APPEND e (lh_permit r (lh_headers m wide))`;`m:num`;n;r;cap;
    ps;h;`wide:lh_family list`;vs] @ tl pack @ [i]) LH_STORED_SHARED) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS)] THEN
  MP_TAC(ISPECL ([k;w;e;`m:num`;b;cap] @ tl tx @
    [`APPEND e (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`;`q:lh_instance->num->num`;
     `roots:lh_family list`;`bundles:(lh_family list)list`;y;r;
     `history:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;l;i]) LH_PACK_ANSWER) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PACK_OK]) THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[LH_ROOT_OPERATIONS; LET_DEF; LET_END_DEF] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [k;y;out;n;r;cap;ps;vs;l;i;`EL i (tys:(lh_entry list#lh_term)list)`;
    `lh_common_answer (k:num->A->bool) w e m b cap wide (lh_pars (HD fs)) (lh_height (HD fs)) vs`]
    LH_PEER_FULL) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
