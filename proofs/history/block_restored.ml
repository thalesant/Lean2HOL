(* For each issued base tuple, keep the owner laws and one comparison
   on all its legal coordinates. No recursor installation occurs here. *)
let LH_BLOCK_RESTORED = new_definition
 `lh_block_restored (k:num->A->bool) w e a m fs ks hits wide vs <=>
    !r. lh_backs e a r ==>
      let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
      let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
      let v = lh_root_table k w e m b cap fs wide ps h vs in
      (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f) /\
      ?q roots bundles.
        let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
        lh_renaming e m fs ps ks hits wide q roots bundles /\
        (!xs d z. lh_walk_fields k w b (\j. lh_star k) ps xs d /\ lh_index_domain k w b d wide z ==>
           lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z)`;;

let LH_RESTORED_ISSUE = prove
 (`!k:num->A->bool w e a m fs ks hits wide vs packs limit f j ns.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_block_restored k w e a m fs ks hits wide vs /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\
    MEM (lh_checked (lh_cname (EL j (lh_ctors f))) ns) (lh_record_out e a)
    ==> let b = lh_select_levels e a ns and cap = lh_select_cap e a in
        let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_root_table k w e m b cap fs wide ps h vs in
        lh_owner_laws k w v m b ps h f`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`limit:num`;`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`;`f:lh_family`;`EL j (lh_ctors f)`;`ns:num list`]
    LH_RECORD_CTOR_KEY) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MEM_EL]; STRIP_TAC] THEN
  MP_TAC(SPECL [`limit:num`;`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `lh_cname (EL j (lh_ctors f))`;`ns:num list`] LH_BACKING_KEY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `LENGTH (ns:num list) = m` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_LIST_OF_SEQ]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `s:num->num` o GEN_REWRITE_RULE I [LH_BLOCK_RESTORED]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `LENGTH (ns:num list) = m`]) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[ASSUME `MEM (f:lh_family) fs`]);;

let LH_RESTORED_CTORS = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs limit.
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    let env = lh_record_out e a in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\ lh_block_restored k w e a m fs ks hits wide vs
    ==> lh_prepared env /\ lh_indexed env /\ lh_same_keys e env /\
        lh_agrees (lh_vocab e) w pub /\ lh_ctor_data k pub env /\
        (!caller. lh_agrees (lh_vocab env) pub caller ==> lh_ctor_data k caller env)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_prepared e /\ lh_prepared (lh_record_out e a) /\
     lh_indexed (lh_record_out e a) /\ lh_same_keys e (lh_record_out e a)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE; LH_RECORD_STEP; LH_TX_CHAIN; LH_KEYS_STEP]; ALL_TAC] THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> STRIP_ASSUME_TAC
    (MATCH_MP LH_INSTALL_SPLIT (MATCH_MP LH_BACKED_INSTALL (CONJ th p))))) THEN
  let e = `e:lh_item list` and a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let k = `k:num->A->bool` and w = `w:lh_symbol->A list->A` and raw = `raw:lh_symbol->A`
  and next = `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A` in
  MP_TAC(ISPECL ([k;raw;next;e;w;a] @ tx @ [e]) LH_PEERS_PRESERVE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_FRESH; MEM_APPEND];
    STRIP_TAC] THEN
  MP_TAC(ISPECL ([k;raw;`lh_with_peers (k:num->A->bool) raw next`;`limit:num`;e;w;a] @ tx)
    LH_BLOCK_CTOR_DATA) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[LH_AGREES];
      REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC
        (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RESTORED_ISSUE) THEN
      MAP_EVERY EXISTS_TAC [`ks:lh_instance list`;`hits:lh_hit list`;
        `packs:lh_pack list`;`limit:num`;`j:num`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LH_CTOR_DATA] THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_EARLIER_CTOR THEN
  MAP_EVERY EXISTS_TAC [`lh_advance (k:num->A->bool) raw
    (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a`;`lh_record_out e a`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[LH_SAME_KEYS; SUBSET_REFL]);;
