let LH_PEERS_PRESERVE = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs env.
    let handler = lh_with_roots k (lh_with_ctors k next) in
    let full = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_prepared env /\ lh_fresh env (lh_concat_map lh_peer_names packs)
    ==> lh_agrees (lh_vocab env) (next e w a) (lh_with_peers k raw next e w a) /\
        lh_agrees (lh_vocab env) (lh_advance k raw handler e w a) (lh_advance k raw full e w a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. z IN lh_vocab env ==>
      (lh_with_peers (k:num->A->bool) raw next e w a z = next e w a z)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_WITH_PEERS] THEN
    COND_CASES_TAC THENL [ALL_TAC; REFL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [LH_PEER_ENTRY]) THEN
    ASM_REWRITE_TAC[injectivity "lh_tx"] THEN CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `MEM c (lh_concat_map lh_peer_names packs)` ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PEER_SOURCE]) THEN
      REWRITE_TAC[LH_MEM_FLAT] THEN EXISTS_TAC `lh_peers n l peers tys rows` THEN
      ASM_SIMP_TAC[LH_PEER_NAMES; MEM_EL];
      ASM_MESON_TAC[LH_VOCAB_NAMED; LH_NAMED; LH_FRESH]];
    ASM_SIMP_TAC[LH_AGREES; LH_ADVANCE; LH_DECIDE; LH_WITH_ROOTS; LH_WITH_CTORS]]);;

let LH_PEER_PERMIT = prove
 (`!e m fs vs packs r.
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs)
    ==> lh_fresh (APPEND e (lh_permit r (lh_skeleton m fs vs))) (lh_concat_map lh_peer_names packs) /\
        lh_fresh e (lh_concat_map lh_peer_names packs)`,
  REWRITE_TAC[LH_FRESH; LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM; distinctness "lh_item"] THEN
  MESON_TAC[]);;

let LH_BACKED_PEER_KEYS = prove
 (`!e a s m fs ks hits wide vs packs n l peers tys rows.
    lh_backs e a s /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_peers n l peers tys rows) packs
    ==> lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
        LENGTH peers = LENGTH vs /\
        (!i. i < LENGTH vs ==>
          MEM (lh_sig (EL i peers) n (lh_close (FST (EL i tys)) (SND (EL i tys)))) (FST (SND a)) /\
          MEM (lh_checked (EL i peers) (list_of_seq s n)) (lh_contribution a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p ->
    STRIP_ASSUME_TAC(MATCH_MP LH_INSTALL_SPLIT (MATCH_MP LH_BACKED_INSTALL (CONJ th p))))) THEN
  SUBGOAL_THEN `LENGTH (peers:num list) = LENGTH (vs:lh_view list)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM ALL_MEM]) THEN
    DISCH_THEN(MP_TAC o SPEC `lh_peers n l peers tys rows`) THEN
    ASM_REWRITE_TAC[LH_PACK_OK] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (TAUT `(p /\ (p ==> q)) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT] THEN
    DISJ2_TAC THEN EXISTS_TAC `lh_peers n l peers tys rows` THEN
    ASM_REWRITE_TAC[LH_PUBLISH; MEM_APPEND; LH_STORED_SIGS; MEM_MAP; LH_MEM_ENUM] THEN
    DISJ1_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REWRITE_TAC[LH_CONTRIBUTION; MEM_APPEND; LH_MEM_FLAT] THEN
    DISJ2_TAC THEN EXISTS_TAC `lh_grants s (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))` THEN
    REWRITE_TAC[I_THM; LH_GRANT_ITEM] THEN ASM_MESON_TAC[LH_BACKS]]);;

let LH_PEER_PUBLICATION = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows.
    let r = lh_select_levels e a (list_of_seq s n) and cap = lh_select_cap e a in
    let b = lh_select_levels e a (list_of_seq r m) in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let full = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    let pub = lh_advance k raw full e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    let ans = lh_common_answer k w e m b cap wide ps h vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    MEM (lh_peers n l peers tys rows) packs /\
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f)
    ==> lh_agrees (lh_vocab e) w (lh_with_peers k raw next e w a) /\
        lh_agrees (lh_vocab out) y pub /\ lh_live k out pub /\
        (!i. i < LENGTH vs ==>
          pub (lh_global (EL i peers) (list_of_seq r n)) [] =
          lh_curried_peer k y r ps vs l i ans)`,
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
  use (SPECL ([e;a;`s:num->num`] @ tx @ pack) LH_BACKED_PEER_KEYS) THEN
  let r = `lh_select_levels e a (list_of_seq s n)` in
  let out = `APPEND e (lh_permit (lh_select_levels e a (list_of_seq s n)) (lh_skeleton m fs vs))` in
  use (SPECL [e;`m:num`;`fs:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;r] LH_PEER_PERMIT) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE]) THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[LH_LIVE] (ASSUME `lh_live (k:num->A->bool) e w`))) THEN
  use (ISPECL (inputs @ [out]) LH_PEERS_PRESERVE) THEN
  use (ISPECL (inputs @ [e]) LH_PEERS_PRESERVE) THEN
  let newnext = list_mk_comb(`lh_with_peers:(num->A->bool)->(lh_symbol->A)->
    (lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A)->
    lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`,
    [hd inputs;el 1 inputs;el 2 inputs]) in
  SUBGOAL_THEN `lh_agrees (lh_vocab e) w (lh_with_peers (k:num->A->bool) raw next e w a)`
    ASSUME_TAC THENL [ASM_MESON_TAC[LH_AGREES]; ALL_TAC] THEN
  let public = map (fun t -> if t = el 2 inputs then newnext else t) inputs in
  use (ISPECL (public @ [`s:num->num`] @ pack) LH_PACK_SKELETON) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL (inputs @ [`EL i (peers:num list)`;`list_of_seq (s:num->num) n`;`n:num`;
    `l:lh_level`;`i:num`]) LH_ADVANCE_PEER) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PEER_VALUE] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[LH_PEER_SOURCE] THEN
      MAP_EVERY EXISTS_TAC [`peers:num list`;`tys:(lh_entry list#lh_term)list`;
        `rows:(num#num#num#lh_shape list#lh_term)list`] THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[]]);;
