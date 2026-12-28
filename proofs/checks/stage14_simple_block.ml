(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_SIMPLE_CODES; LH_SIMPLE_RESTORED; LH_APPEND_BLOCK;
     LH_RESTORED_STEP; LH_SIMPLE_BLOCK; LH_EMPTY_USES;
     LH_TWO_GENERAL] in
  if List.length results <> 7 || List.length (List.sort_uniq compare results) <> 7
  then failwith "stage 14 simple_block inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 simple_block result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_SIMPLE_CODES" LH_SIMPLE_CODES
    `!k:num->A->bool raw next limit history m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let handler = lh_with_roots k next and e = lh_record_run [] history in
    let w = lh_prefix_table k raw handler history in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    lh_prefix_ready k raw handler limit history /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (lh_leval r h = 0 ==> ks = [])
    ==> !z. lh_index_domain k w r d wide z ==>
        lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z`;
  lh_check "LH_SIMPLE_RESTORED" LH_SIMPLE_RESTORED
    `!k:num->A->bool raw next limit history a m fs ks hits wide vs packs.
    let handler = lh_with_roots k next and e = lh_record_run [] history in
    let w = lh_prefix_table k raw handler history in
    lh_prefix_ready k raw handler limit history /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    (!s. lh_backs e a s /\ lh_leval (lh_select_levels e a (list_of_seq s m)) (lh_height (HD fs)) = 0
         ==> ks = [])
    ==> lh_block_restored k w e a m fs ks hits wide vs`;
  lh_check "LH_APPEND_BLOCK" LH_APPEND_BLOCK
    `!k:num->A->bool raw handler limit history a m fs ks hits wide vs packs.
    let e = lh_record_run [] history and w = lh_prefix_table k raw handler history in
    lh_prefix_ready k raw handler limit history /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_extension_data k e w (lh_record_out e a) (lh_advance k raw handler e w a)
    ==> lh_prefix_ready k raw handler limit (APPEND history [a]) /\
        lh_record_run [] (APPEND history [a]) = lh_record_out e a /\
        lh_prefix_table k raw handler (APPEND history [a]) = lh_advance k raw handler e w a`;
  lh_check "LH_RESTORED_STEP" LH_RESTORED_STEP
    `!k:num->A->bool raw next limit history a m fs ks hits wide vs packs.
    let handler = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    let e = lh_record_run [] history and w = lh_prefix_table k raw handler history in
    let after = APPEND history [a] in
    let env = lh_record_run [] after and pub = lh_prefix_table k raw handler after in
    lh_prefix_ready k raw handler limit history /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\ lh_block_restored k w e a m fs ks hits wide vs
    ==> lh_prefix_ready k raw handler limit after /\ lh_live k env pub /\ lh_indexed env /\
        lh_agrees (lh_vocab e) w pub /\ lh_same_keys e env /\ lh_ctor_data k pub env /\
        lh_prior_uses k pub env /\ lh_extension_data k e w env pub /\
        (!caller n r cap. lh_agrees (lh_vocab env) pub caller ==>
          lh_installed_nodes k caller env env n r cap /\ lh_installed_peers k caller env n r cap)`;
  lh_check "LH_SIMPLE_BLOCK" LH_SIMPLE_BLOCK
    `!k:num->A->bool raw next limit history a m fs ks hits wide vs packs.
    let handler = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    let e = lh_record_run [] history and w = lh_prefix_table k raw handler history in
    let after = APPEND history [a] in
    let env = lh_record_run [] after and pub = lh_prefix_table k raw handler after in
    lh_prefix_ready k raw handler limit history /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\
    (!s. lh_backs e a s /\ lh_leval (lh_select_levels e a (list_of_seq s m)) (lh_height (HD fs)) = 0
         ==> ks = [])
    ==> lh_block_restored k w e a m fs ks hits wide vs /\
        lh_prefix_ready k raw handler limit after /\ lh_live k env pub /\ lh_indexed env /\
        lh_agrees (lh_vocab e) w pub /\ lh_same_keys e env /\ lh_ctor_data k pub env /\
        lh_prior_uses k pub env /\ lh_extension_data k e w env pub /\
        (!caller n r cap. lh_agrees (lh_vocab env) pub caller ==>
          lh_installed_nodes k caller env env n r cap /\ lh_installed_peers k caller env n r cap)`;
  lh_check "LH_EMPTY_USES" LH_EMPTY_USES
    `!k:num->A->bool y. lh_ctor_data k y [] /\ lh_prior_uses k y []`;
  lh_check "LH_TWO_GENERAL" LH_TWO_GENERAL
    `!k:num->A->bool raw next s.
    let handler = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    let history = [lh_two_record s] and env = lh_permit s lh_two_out in
    let pub = lh_prefix_table k raw handler history in
    oc_sizes k ==>
      lh_prefix_ready k raw handler 3 history /\ lh_live k env pub /\
      lh_ctor_data k pub env /\ lh_prior_uses k pub env /\
      (!caller n r cap. lh_agrees (lh_vocab env) pub caller ==>
         lh_installed_nodes k caller env env n r cap /\ lh_installed_peers k caller env n r cap) /\
      (!m r cap g x y t. lh_derives env m r cap (lh_eq g x y t)
         ==> lh_holds k pub r g x y t)`;;
