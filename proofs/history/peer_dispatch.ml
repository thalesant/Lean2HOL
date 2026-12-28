let LH_PACK_POSITION = prove
 (`!packs p q i j.
    let xs = lh_peer_names p and ys = lh_peer_names q in
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_peer_names packs) /\
    MEM p packs /\ MEM q packs /\ i < LENGTH xs /\ j < LENGTH ys /\ EL i xs = EL j ys
    ==> p = q /\ i = j`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p:lh_pack = q` SUBST_ALL_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_FLAT_UNIQUE) THEN
    DISCH_THEN(MP_TAC o SPECL [`p:lh_pack`;`q:lh_pack`;`EL j (lh_peer_names q)`]) THEN
    ASM_MESON_TAC[MEM_EL];
    FIRST_ASSUM(MP_TAC o SPEC `q:lh_pack` o MATCH_MP LH_FLAT_PIECE) THEN
    ASM_MESON_TAC[LH_DISTINCT_EL]]);;

let LH_PEER_FRESH = prove
 (`!e m fs vs packs p i.
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
    MEM p packs /\ i < LENGTH (lh_peer_names p)
    ==> ~lh_named e (EL i (lh_peer_names p)) /\ ~MEM (EL i (lh_peer_names p)) (lh_names fs)`,
  REWRITE_TAC[LH_FRESH; MEM_APPEND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (EL i (lh_peer_names p)) (lh_concat_map lh_peer_names packs)`
    ASSUME_TAC THENL
   [REWRITE_TAC[LH_MEM_FLAT] THEN ASM_MESON_TAC[MEM_EL]; ALL_TAC] THEN
  REWRITE_TAC[LH_NAMED; LH_NAMES; MEM_APPEND; MEM_MAP; LH_MEM_FLAT] THEN
  ASM_MESON_TAC[LH_SKELETON_ITEMS; MEM_MAP]);;

let LH_PEER_SOURCE = new_definition
 `lh_peer_source packs c n l i <=>
    ?peers tys rows. MEM (lh_peers n l peers tys rows) packs /\
       i < LENGTH peers /\ c = EL i peers`;;

let LH_PEER_UNIQUE = prove
 (`!packs c n l i m v j.
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_peer_names packs) /\
    lh_peer_source packs c n l i /\ lh_peer_source packs c m v j
    ==> n = m /\ l = v /\ i = j`,
  REWRITE_TAC[LH_PEER_SOURCE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`packs:lh_pack list`;`lh_peers n l peers tys rows`;
    `lh_peers m v peers' tys' rows'`;`i:num`;`j:num`] LH_PACK_POSITION) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PEER_NAMES; injectivity "lh_pack"] THEN ASM_MESON_TAC[]);;

let LH_SOURCE_FRESH = prove
 (`!e m fs vs packs c n l i.
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
    lh_peer_source packs c n l i
    ==> ~lh_named e c /\ ~MEM c (lh_names fs)`,
  REWRITE_TAC[LH_PEER_SOURCE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`fs:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;
     `lh_peers n l peers tys rows`;`i:num`] LH_PEER_FRESH) THEN ASM_REWRITE_TAC[LH_PEER_NAMES]);;

let LH_PEER_VALUE = new_definition
 `lh_peer_value (k:num->A->bool) raw next e w a m fs wide vs ns l i =
    let r = lh_select_levels e a ns and cap = lh_select_cap e a in
    let b = lh_select_levels e a (list_of_seq r m) in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let ans = lh_common_answer k w e m b cap wide ps h vs in
    lh_curried_peer k y r ps vs l i ans`;;

let LH_PEER_ENTRY = new_definition
 `lh_peer_entry (k:num->A->bool) raw next e w a z t <=>
    ?m fs ks hits wide vs packs c ns n l i.
      FST a = lh_inductives m fs ks hits wide vs packs /\
      z = lh_global c ns /\ MEM (lh_checked c ns) (lh_contribution a) /\
      lh_peer_source packs c n l i /\
      t = (\xs:A list. lh_peer_value k raw next e w a m fs wide vs ns l i)`;;

let LH_WITH_PEERS = new_definition
 `lh_with_peers (k:num->A->bool) raw next e w a z =
    if ?t. lh_peer_entry k raw next e w a z t then @t. lh_peer_entry k raw next e w a z t
    else next e w a z`;;

let LH_PEER_DISPATCH = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs c ns n l i.
    FST a = lh_inductives m fs ks hits wide vs packs /\
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_peer_names packs) /\
    lh_peer_source packs c n l i /\ MEM (lh_checked c ns) (lh_contribution a)
    ==> lh_with_peers k raw next e w a (lh_global c ns) =
          (\xs. lh_peer_value k raw next e w a m fs wide vs ns l i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_WITH_PEERS; LH_PEER_ENTRY; injectivity "lh_tx"; injectivity "lh_symbol"] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN BETA_TAC THEN GEN_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(SPECL [`packs:lh_pack list`;`c:num`;`n':num`;`l':lh_level`;`i':num`;
        `n:num`;`l:lh_level`;`i:num`] LH_PEER_UNIQUE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`n:num`;`l:lh_level`;`i:num`] THEN ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[]]);;

let LH_ADVANCE_PEER = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs c ns n l i.
    let handler = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
    lh_peer_source packs c n l i /\ MEM (lh_checked c ns) (lh_contribution a)
    ==> lh_advance k raw handler e w a (lh_global c ns) [] =
        lh_peer_value k raw next e w a m fs wide vs ns l i`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun a ->
    STRIP_ASSUME_TAC(MATCH_MP LH_SOURCE_FRESH (CONJ th a)))) THEN
  SUBGOAL_THEN `~MEM c (MAP lh_name fs) /\
    ~(?f j. MEM f fs /\ j < LENGTH (lh_ctors f) /\ c = lh_cname (EL j (lh_ctors f)))`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~MEM c (lh_names fs)` THEN
    REWRITE_TAC[LH_NAMES; MEM_APPEND; LH_MEM_FLAT; MEM_MAP] THEN MESON_TAC[MEM_EL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    `e:lh_item list`;`w:lh_symbol->A list->A`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`;`c:num`;`ns:num list`;`n:num`;`l:lh_level`;`i:num`]
     LH_PEER_DISPATCH) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_FRESH]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[LH_ADVANCE; LH_DECIDE; LH_WITH_ROOTS; LH_ROOT_ENTRY; LH_WITH_CTORS;
    LH_CTOR_ENTRY; injectivity "lh_tx"; injectivity "lh_symbol"] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_FIELD_ENTRY; distinctness "lh_symbol"]);;
