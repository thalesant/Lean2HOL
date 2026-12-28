(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PEER_SOURCE; LH_PEER_VALUE; LH_PEER_ENTRY;
     LH_WITH_PEERS; LH_PACK_POSITION; LH_PEER_FRESH;
     LH_PEER_UNIQUE; LH_SOURCE_FRESH; LH_PEER_DISPATCH;
     LH_ADVANCE_PEER; LH_PEERS_PRESERVE; LH_PEER_PERMIT;
     LH_BACKED_PEER_KEYS; LH_PEER_PUBLICATION; LH_GENERATED_LIVE;
     LH_STORED_PEER_VALUE; LH_PUBLISHED_PEER; LH_PUBLISHED_PACK] in
  if List.length results <> 18 || List.length (List.sort_uniq compare results) <> 18
  then failwith "stage 14 published_pack inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 published_pack result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PACK_POSITION" LH_PACK_POSITION
    `!packs p q i j.
    let xs = lh_peer_names p and ys = lh_peer_names q in
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_peer_names packs) /\
    MEM p packs /\ MEM q packs /\ i < LENGTH xs /\ j < LENGTH ys /\ EL i xs = EL j ys
    ==> p = q /\ i = j`;
  lh_check "LH_PEER_FRESH" LH_PEER_FRESH
    `!e m fs vs packs p i.
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
    MEM p packs /\ i < LENGTH (lh_peer_names p)
    ==> ~lh_named e (EL i (lh_peer_names p)) /\ ~MEM (EL i (lh_peer_names p)) (lh_names fs)`;
  lh_check "LH_PEER_UNIQUE" LH_PEER_UNIQUE
    `!packs c n l i m v j.
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_peer_names packs) /\
    lh_peer_source packs c n l i /\ lh_peer_source packs c m v j
    ==> n = m /\ l = v /\ i = j`;
  lh_check "LH_SOURCE_FRESH" LH_SOURCE_FRESH
    `!e m fs vs packs c n l i.
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
    lh_peer_source packs c n l i
    ==> ~lh_named e c /\ ~MEM c (lh_names fs)`;
  lh_check "LH_PEER_DISPATCH" LH_PEER_DISPATCH
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs c ns n l i.
    FST a = lh_inductives m fs ks hits wide vs packs /\
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_peer_names packs) /\
    lh_peer_source packs c n l i /\ MEM (lh_checked c ns) (lh_contribution a)
    ==> lh_with_peers k raw next e w a (lh_global c ns) =
          (\xs. lh_peer_value k raw next e w a m fs wide vs ns l i)`;
  lh_check "LH_ADVANCE_PEER" LH_ADVANCE_PEER
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs c ns n l i.
    let handler = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
    lh_peer_source packs c n l i /\ MEM (lh_checked c ns) (lh_contribution a)
    ==> lh_advance k raw handler e w a (lh_global c ns) [] =
        lh_peer_value k raw next e w a m fs wide vs ns l i`;
  lh_check "LH_PEERS_PRESERVE" LH_PEERS_PRESERVE
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs env.
    let handler = lh_with_roots k (lh_with_ctors k next) in
    let full = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_prepared env /\ lh_fresh env (lh_concat_map lh_peer_names packs)
    ==> lh_agrees (lh_vocab env) (next e w a) (lh_with_peers k raw next e w a) /\
        lh_agrees (lh_vocab env) (lh_advance k raw handler e w a) (lh_advance k raw full e w a)`;
  lh_check "LH_PEER_PERMIT" LH_PEER_PERMIT
    `!e m fs vs packs r.
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs)
    ==> lh_fresh (APPEND e (lh_permit r (lh_skeleton m fs vs))) (lh_concat_map lh_peer_names packs) /\
        lh_fresh e (lh_concat_map lh_peer_names packs)`;
  lh_check "LH_BACKED_PEER_KEYS" LH_BACKED_PEER_KEYS
    `!e a s m fs ks hits wide vs packs n l peers tys rows.
    lh_backs e a s /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_peers n l peers tys rows) packs
    ==> lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
        LENGTH peers = LENGTH vs /\
        (!i. i < LENGTH vs ==>
          MEM (lh_sig (EL i peers) n (lh_close (FST (EL i tys)) (SND (EL i tys)))) (FST (SND a)) /\
          MEM (lh_checked (EL i peers) (list_of_seq s n)) (lh_contribution a))`;
  lh_check "LH_PEER_PUBLICATION" LH_PEER_PUBLICATION
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows.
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
          lh_curried_peer k y r ps vs l i ans)`;
  lh_check "LH_GENERATED_LIVE" LH_GENERATED_LIVE
    `!k:num->A->bool y pub e exp m r cap ps h wide vs n l peers tys rows.
    lh_live k e y /\ lh_indexed e /\ lh_agrees (lh_vocab e) y pub /\
    lh_pack_ok e exp m r cap ps h wide vs (lh_peers n l peers tys rows) /\
    (!i. i < LENGTH vs ==>
       pub (lh_global (EL i peers) (list_of_seq r n)) [] IN
         lh_el k (lh_eval k y r (\j. lh_star k) (lh_peer_type ps vs l i)))
    ==> lh_live k (APPEND e (lh_permit r (lh_generated_sigs n ps vs l peers))) pub`;
  lh_check "LH_STORED_PEER_VALUE" LH_STORED_PEER_VALUE
    `!k:num->A->bool y pub e n r cap ps vs l i pair c.
    let a = lh_peer_type ps vs l i and b = lh_close (FST pair) (SND pair) in
    let key = lh_global c (list_of_seq r n) and start = \j. lh_star k in
    oc_sizes k /\ lh_live k e y /\ lh_agrees (lh_vocab e) y pub /\
    lh_stored_sig ps vs l r cap (lh_derives e n r cap) i pair /\
    pub key [] IN lh_el k (lh_eval k y r start a)
    ==> lh_eval k y r start a = lh_eval k y r start b /\
        (!s. lh_meets k pub s (lh_value_req c (list_of_seq r n) b))`;
  lh_check "LH_PUBLISHED_PEER" LH_PUBLISHED_PEER
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows q roots bundles i history limit.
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
              ans xs ls ((i,ix),x))`;
  lh_check "LH_PUBLISHED_PACK" LH_PUBLISHED_PACK
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows q roots bundles history limit.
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
                      lh_eval k pub r d rhs)`;;
