(* Select the base assignment once. The pack assignment can have
   extra coordinates. Only the first m determine this layer. *)
let LH_BASE_TABLE = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs s.
    let b = lh_select_levels e a (list_of_seq s m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a)
    ==> lh_install e m b cap fs ks hits wide vs packs (APPEND e (FST (SND a))) /\
        list_of_seq b m = list_of_seq s m /\
        lh_agrees (lh_vocab e) w y /\ lh_agrees (lh_vocab e) w v /\
        lh_live k (APPEND e (lh_permit b (lh_headers m fs))) v /\
        lh_agrees (lh_vocab (APPEND e (lh_permit b (lh_headers m fs)))) v y /\
        (!f. MEM f fs ==>
         (!j. j < LENGTH (lh_ctors f) ==>
            y (lh_global (lh_cname (EL j (lh_ctors f))) (list_of_seq b m)) [] =
              lh_constructor k v m b h f j (EL j (lh_ctors f))) /\
         (!i x. y (lh_projection (lh_name f) i) [x] = lh_select_field k i x))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
     `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let base = `lh_select_levels e a (list_of_seq s m)` in
  let block = [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    `e:lh_item list`;`w:lh_symbol->A list->A`;`a:lh_tx#lh_item list#(lh_item list)list`] @ tx in
  MP_TAC(SPECL [`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `list_of_seq (s:num->num) m`] LH_SELECT_SUPPORTED) THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN ANTS_TAC THENL
   [EXISTS_TAC `s:num->num` THEN ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL ([`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;base] @ tx)
    LH_BACKED_INSTALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP LH_INSTALL_SPLIT th)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_CHECK_FAMILIES]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE]) THEN
  MP_TAC(ISPECL block LH_ADVANCE_CTOR_OLD) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    base;`lh_select_cap e a`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;
    `APPEND e (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`] LH_ROOT_LIVE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))] THEN
  SUBGOAL_THEN `!c t. MEM (lh_sig c m t) (lh_skeleton m fs vs)
     ==> MEM (lh_checked c (list_of_seq (s:num->num) m)) (lh_contribution a)`
    (LABEL_TAC "issue") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_BACKS_ISSUE THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`t:lh_term`] THEN
    ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RECORDED_ROOT) THEN
    MAP_EVERY EXISTS_TAC [`raw:lh_symbol->A`;`lh_with_ctors (k:num->A->bool) next`;
      `ks:lh_instance list`;`hits:lh_hit list`;`packs:lh_pack list`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [GEN_TAC THEN DISCH_TAC THEN REMOVE_THEN "issue" MATCH_MP_TAC THEN
      EXISTS_TAC `lh_header f` THEN REWRITE_TAC[LH_SKELETON_ITEMS] THEN ASM_MESON_TAC[];
      REWRITE_TAC[LH_AGREES]]; ALL_TAC] THEN
  X_GEN_TAC `f:lh_family` THEN DISCH_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL (block @ [`f:lh_family`;`j:num`;`list_of_seq (s:num->num) m`]) LH_ADVANCE_CTOR) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    DISCH_THEN MATCH_MP_TAC THEN REMOVE_THEN "issue" MATCH_MP_TAC THEN
    EXISTS_TAC `lh_con_type m f (EL j (lh_ctors f))` THEN REWRITE_TAC[LH_SKELETON_ITEMS] THEN
    DISJ2_TAC THEN DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`f:lh_family`;`EL j (lh_ctors f)`] THEN
    ASM_SIMP_TAC[MEM_EL];
    REPEAT GEN_TAC THEN MATCH_MP_TAC LH_ADVANCE_FIELD THEN MAP_EVERY EXISTS_TAC tx THEN
    ASM_REWRITE_TAC[]]);;

let LH_EQUAL_GRANTS = prove
 (`!items b s.
    (!i. MEM i items ==> lh_grant b i = lh_grant s i)
    ==> lh_permit b items = lh_permit s items`,
  REWRITE_TAC[LH_PERMIT; APPEND_LCANCEL; LH_GRANTS] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; MEM] THEN ASM_MESON_TAC[]);;

let LH_SKELETON_TUPLE = prove
 (`!b s m fs vs. list_of_seq b m = list_of_seq s m ==>
    lh_permit b (lh_skeleton m fs vs) = lh_permit s (lh_skeleton m fs vs) /\
    lh_permit b (lh_headers m fs) = lh_permit s (lh_headers m fs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC LH_EQUAL_GRANTS THEN
  REWRITE_TAC[LH_SKELETON_ITEMS; LH_HEADERS; MEM_MAP] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_GRANT; LH_FORMAL_KEY]);;

let LH_BASE_SKELETON = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs s.
    let b = lh_select_levels e a (list_of_seq s m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let out = APPEND e (lh_permit s (lh_skeleton m fs vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f)
    ==> lh_agrees (lh_vocab (APPEND e (lh_permit s (lh_headers m fs)))) v y /\
        lh_ctor_data k y out /\ lh_prior_uses k y out /\
        lh_extension_data k e w out y /\ lh_live k out y`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = `lh_select_levels e a (list_of_seq s m)`
  and root = `lh_root_table (k:num->A->bool) w e m (lh_select_levels e a (list_of_seq s m))
     (lh_select_cap e a) fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs`
  and y = `lh_advance (k:num->A->bool) raw (lh_with_roots k (lh_with_ctors k next)) e w a` in
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    `e:lh_item list`;`w:lh_symbol->A list->A`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`s:num->num`] LH_BASE_TABLE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SPLIT) THEN
  MP_TAC(SPECL [base;`s:num->num`;`m:num`;`fs:lh_family list`;`vs:lh_view list`]
    LH_SKELETON_TUPLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM))] THEN
  let args = [`k:num->A->bool`;`e:lh_item list`;`m:num`;base;`lh_select_cap e a`;
    `fs:lh_family list`;`lh_pars (HD fs)`;`lh_height (HD fs)`;`vs:lh_view list`;
    `w:lh_symbol->A list->A`;root;y] in
  MP_TAC(ISPECL args LH_SKELETON_DATA) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL args LH_SKELETON_EXTENSION) THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]);;

let LH_PACK_SKELETON = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    MEM (lh_peers n l peers tys rows) packs /\
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f)
    ==> m <= n /\ list_of_seq r n = list_of_seq s n /\ list_of_seq b m = list_of_seq r m /\
        lh_pack_ok out (APPEND e (lh_permit r (lh_headers m wide))) m r cap ps h wide vs
          (lh_peers n l peers tys rows) /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
        lh_ctor_data k y out /\ lh_prior_uses k y out /\
        lh_extension_data k e w out y /\ lh_live k out y`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let e = `e:lh_item list` and a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  MP_TAC(SPECL ([e;a;`s:num->num`] @ tx @ [`n:num`;`l:lh_level`;`peers:num list`;
    `tys:((lh_entry list)#lh_term)list`;`rows:(num#num#num#(lh_shape list)#lh_term)list`]) LH_PEER_BASE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL [e;a;`s:num->num`;`m:num`;`n:num`] LH_SELECT_RESTRICT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL ([`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    e;`w:lh_symbol->A list->A`;a] @ tx @ [`lh_select_levels e a (list_of_seq s n)`])
    LH_BASE_SKELETON) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]]);;

let LH_SIMPLE_BASE_OWNERS = prove
 (`!k:num->A->bool raw next limit history a m fs ks hits wide vs packs s.
    let handler = lh_with_roots k (lh_with_ctors k next) in
    let e = lh_record_run [] history and w = lh_prefix_table k raw handler history in
    let b = lh_select_levels e a (list_of_seq s m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    lh_prefix_ready k raw handler limit history /\ lh_backs e a s /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ (lh_leval b h = 0 ==> ks = [])
    ==> !f. MEM f fs ==> lh_owner_laws k w v m b ps h f`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SIMPLE_OWNER_LAWS) THEN
  MAP_EVERY EXISTS_TAC [`limit:num`;`lh_select_cap (lh_record_run [] history) a`;
    `ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;
    `packs:lh_pack list`;`APPEND (lh_record_run [] history) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`] THEN
  ASM_REWRITE_TAC[LH_AGREES] THEN MATCH_MP_TAC LH_BACKED_INSTALL THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`lh_record_run [] history`;
    `a:lh_tx#lh_item list#(lh_item list)list`;`list_of_seq (s:num->num) m`] LH_SELECT_SUPPORTED) THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN ANTS_TAC THENL
   [EXISTS_TAC `s:num->num` THEN ASM_REWRITE_TAC[]; MESON_TAC[]]);;
