(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_BLOCK_RESTORED; LH_CALLER_OPERATIONS; LH_CALLER_LEVELS;
     LH_SELECTED_INSTANCE; LH_PRIOR_INSTANCE; LH_BLOCK_GROUP_MEMBER;
     LH_RESTORED_ISSUE; LH_RESTORED_CTORS; LH_NEW_INSTANCE;
     LH_RESTORED_PEERS; LH_BLOCK_ROLES; LH_RESTORED_USES] in
  if List.length results <> 12 || List.length (List.sort_uniq compare results) <> 12
  then failwith "stage 14 restored_peers inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 restored_peers result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_CALLER_OPERATIONS" LH_CALLER_OPERATIONS
    `!k:num->A->bool w v pub:lh_symbol->A list->A caller m b fs ps h.
    lh_root_operations k w v pub m b fs ps h /\
    (!c. MEM c (lh_names fs) ==>
         pub (lh_global c (list_of_seq b m)) = caller (lh_global c (list_of_seq b m)))
    ==> lh_root_operations k w v caller m b fs ps h`;
  lh_check "LH_CALLER_LEVELS" LH_CALLER_LEVELS
    `!g us m n r b. LENGTH us = n /\ list_of_seq r n = MAP (lh_leval g) us /\
    m <= n /\ list_of_seq b m = list_of_seq r m
    ==> list_of_seq (lh_leval g o lh_actuals us) m = list_of_seq b m`;
  lh_check "LH_SELECTED_INSTANCE" LH_SELECTED_INSTANCE
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows q roots bundles history limit
     caller bound g ceil z us args ls bodies.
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
       lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z) /\
    lh_step_check lh_catalog limit e a /\ list_of_seq s n = MAP (lh_leval g) us /\
    ~MEM lh_templates (lh_record_out e a) /\ lh_ctor_data k caller (lh_record_out e a) /\
    lh_agrees (lh_vocab (lh_record_out e a)) pub caller /\
    (?i js x t. lh_peer_at (lh_record_out e a) bound g ceil n l vs peers bodies i us args ls js /\
       lh_supplied_prefix k caller (lh_record_out e a) bound g ceil z (EL i peers) us
         (lh_recur_args args ls js x) t)
    ==> lh_peer_instance k caller (lh_record_out e a) bound g ceil z n l vs peers bodies us args ls`;
  lh_check "LH_PRIOR_INSTANCE" LH_PRIOR_INSTANCE
    `!k:num->A->bool w e out m r cap u n l vs peers bodies us ps ls.
    lh_register e /\ lh_indexed e /\ lh_same_keys e out /\ ~MEM lh_templates out /\
    lh_installed_peers k w e m r cap /\ MEM (lh_group n l vs peers bodies) e /\
    (?i js z t. lh_peer_at out m r cap n l vs peers bodies i us ps ls js /\
        lh_supplied_prefix k w out m r cap u (EL i peers) us (lh_recur_args ps ls js z) t)
    ==> lh_peer_instance k w out m r cap u n l vs peers bodies us ps ls`;
  lh_check "LH_BLOCK_GROUP_MEMBER" LH_BLOCK_GROUP_MEMBER
    `!limit e a m fs ks hits wide vs packs n l views peers bodies.
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_group n l views peers bodies) (lh_record_out e a) /\
    ~MEM (lh_group n l views peers bodies) e
    ==> views = vs /\ ?tys rows. MEM (lh_peers n l peers tys rows) packs`;
  lh_check "LH_RESTORED_ISSUE" LH_RESTORED_ISSUE
    `!k:num->A->bool w e a m fs ks hits wide vs packs limit f j ns.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_block_restored k w e a m fs ks hits wide vs /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\
    MEM (lh_checked (lh_cname (EL j (lh_ctors f))) ns) (lh_record_out e a)
    ==> let b = lh_select_levels e a ns and cap = lh_select_cap e a in
        let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_root_table k w e m b cap fs wide ps h vs in
        lh_owner_laws k w v m b ps h f`;
  lh_check "LH_RESTORED_CTORS" LH_RESTORED_CTORS
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs limit.
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    let env = lh_record_out e a in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\ lh_block_restored k w e a m fs ks hits wide vs
    ==> lh_prepared env /\ lh_indexed env /\ lh_same_keys e env /\
        lh_agrees (lh_vocab e) w pub /\ lh_ctor_data k pub env /\
        (!caller. lh_agrees (lh_vocab env) pub caller ==> lh_ctor_data k caller env)`;
  lh_check "LH_NEW_INSTANCE" LH_NEW_INSTANCE
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs history limit
     caller bound g ceil z n l peers tys rows us args ls bodies.
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    let env = lh_record_out e a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\ lh_block_restored k w e a m fs ks hits wide vs /\
    ~MEM lh_templates env /\ lh_ctor_data k caller env /\ lh_agrees (lh_vocab env) pub caller /\
    MEM (lh_peers n l peers tys rows) packs /\
    (?i js x t. lh_peer_at env bound g ceil n l vs peers bodies i us args ls js /\
       lh_supplied_prefix k caller env bound g ceil z (EL i peers) us (lh_recur_args args ls js x) t)
    ==> lh_peer_instance k caller env bound g ceil z n l vs peers bodies us args ls`;
  lh_check "LH_RESTORED_PEERS" LH_RESTORED_PEERS
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs history limit.
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    let env = lh_record_out e a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\ lh_block_restored k w e a m fs ks hits wide vs
    ==> lh_ctor_data k pub env /\ lh_agrees (lh_vocab e) w pub /\
        !caller bound g ceil. lh_agrees (lh_vocab env) pub caller ==>
          lh_installed_peers k caller env bound g ceil`;
  lh_check "LH_BLOCK_ROLES" LH_BLOCK_ROLES
    `!limit e a m fs ks hits wide vs packs.
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs
    ==> !op c. MEM (lh_roleof op c) (lh_record_out e a) <=> MEM (lh_roleof op c) e`;
  lh_check "LH_RESTORED_USES" LH_RESTORED_USES
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs history limit.
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    let env = lh_record_out e a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\ lh_block_restored k w e a m fs ks hits wide vs
    ==> lh_prepared env /\ lh_indexed env /\ lh_same_keys e env /\
        lh_agrees (lh_vocab e) w pub /\ lh_ctor_data k pub env /\ lh_prior_uses k pub env`;;
