(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PREFIX_FACTS; LH_ALL_PREFIX_FACTS; LH_REALIZED_PREFIX;
     LH_BLOCK_HANDLER; LH_INDUCTIVE_RECORD; LH_CORE_HANDLER;
     LH_COMPARISON_ACCESS; LH_GHOST_ACCESS; LH_PREFIX_OBSERVER;
     LH_PREFIX_SELECTION; LH_COMMON_OBSERVERS; LH_FACTS_HERE;
     LH_FACTS_BEFORE; LH_FACTS_ADVANCE; LH_PREFIX_COMPARISON;
     LH_WATCHED_HISTORY; LH_OBSERVED_HISTORY; LH_PREDICATES_FROM_PREFIXES;
     LH_BLOCK_FROM_PREFIXES; LH_INITIAL_PREFIX_FACTS; LH_PEERS_RAW;
     LH_NO_NEW_BLOCKS; LH_ORDINARY_STATIC; LH_STATIC_FACTS;
     LH_REALIZED_EARLIER; LH_REALIZED_HERE; LH_REALIZED_ADVANCE;
     LH_HISTORY_ORDINARY; LH_BLOCK_HANDLER_AT; LH_HANDLER_OTHER;
     LH_INDUCTIVE_ADVANCE; LH_CORE_ADVANCE; LH_CORE_RUN;
     LH_REALIZED_ELIM; LH_CORE_HISTORY_SOUND] in
  if List.length results <> 35 || List.length (List.sort_uniq compare results) <> 35
  then failwith "stage 14 core_history inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 core_history result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_COMPARISON_ACCESS" LH_COMPARISON_ACCESS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles
    ==> lh_fresh e (lh_names wide) /\ lh_agrees (lh_vocab e) w u /\
        lh_live k (APPEND e (lh_permit r (lh_headers m wide))) u`;
  lh_check "LH_GHOST_ACCESS" LH_GHOST_ACCESS
    `!k:num->A->bool y u old m r wide a.
    let exp = APPEND old (lh_permit r (lh_headers m wide)) in
    let g = lh_spare exp in
    let z = lh_ghost_value u g a in
    lh_agrees (lh_vocab old) y u /\ lh_live k exp u
    ==> ~lh_named exp g /\ ~lh_named old g /\ lh_agrees (lh_vocab old) y z /\ lh_live k exp z`;
  lh_check "LH_PREFIX_OBSERVER" LH_PREFIX_OBSERVER
    `!k:num->A->bool raw next limit xs ys w m r cap wide P g note ps base.
    let l = APPEND xs ys and handler = lh_with_roots k next in
    let public = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let N = lh_role_mask k v public and J = lh_projection_tag public in
    let G = lh_overlay P wide (lh_global g []) note in
    lh_prefix_ready k raw handler limit l /\ lh_frozen_bank k v public P /\
    lh_fresh old (lh_names wide) /\ ~lh_named old g /\ ~lh_named e g /\ lh_ctor_data k v public /\
    lh_ctor_data k y old /\ lh_prior_uses k y old /\ lh_agrees (lh_vocab old) y w /\ lh_live k e w
    ==> lh_earlier_observer k w old m r cap N J G wide ps base g`;
  lh_check "LH_PREFIX_SELECTION" LH_PREFIX_SELECTION
    `!k:num->A->bool raw next limit l w m r cap wide P ps label i.
    let handler = lh_with_roots k next and public = lh_record_run [] l in
    let v = lh_prefix_table k raw handler l in
    let e = APPEND public (lh_permit r (lh_headers m wide)) in
    let N = lh_role_mask k v public and J = lh_projection_tag public in
    let key = lh_global (lh_name (EL i wide)) (list_of_seq r m) in
    let note = lh_header_mark k N (label i) (w key []) (LENGTH (lh_indices (EL i wide))) (LENGTH ps) in
    let H = lh_overlay P wide key note in
    lh_prefix_ready k raw handler limit l /\ lh_frozen_bank k v public P /\
    lh_fresh public (lh_names wide) /\ i < LENGTH wide /\ lh_ctor_data k v public /\
    lh_prior_uses k v public /\ lh_agrees (lh_vocab public) v w /\ lh_live k e w
    ==> lh_selected_scope k w e m r cap wide ps N J H label i`;
  lh_check "LH_COMMON_OBSERVERS" LH_COMMON_OBSERVERS
    `!k:num->A->bool raw next limit xs ys P u0 u x r d n r0 c gs wide0 m cap fs wide B i.
    let l = APPEND xs ys and handler = lh_with_roots k next in
    let old = lh_record_run [] xs and e = lh_record_run [] l in
    let y = lh_prefix_table k raw handler xs and v = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_frozen_bank k v e P /\
    lh_ctor_data k y old /\ lh_prior_uses k y old /\ lh_ctor_data k v e /\ lh_prior_uses k v e /\
    lh_fresh old (lh_names wide0) /\ lh_agrees (lh_vocab old) y u0 /\
    lh_live k (APPEND old (lh_permit r0 (lh_headers n wide0))) u0 /\
    lh_fresh e (lh_names wide) /\ lh_agrees (lh_vocab e) v u /\
    lh_live k (APPEND e (lh_permit r (lh_headers m wide))) u /\ i < LENGTH wide
    ==> lh_comparison_watches k u0 u x r d old n r0 c gs wide0 e m cap fs wide B i`;
  lh_check "LH_FACTS_HERE" LH_FACTS_HERE
    `!k:num->A->bool raw handler l.
    lh_all_prefix_facts k raw handler l ==> lh_prefix_facts k raw handler l`;
  lh_check "LH_FACTS_BEFORE" LH_FACTS_BEFORE
    `!k:num->A->bool raw handler xs ys.
    lh_all_prefix_facts k raw handler (APPEND xs ys) ==> lh_all_prefix_facts k raw handler xs`;
  lh_check "LH_FACTS_ADVANCE" LH_FACTS_ADVANCE
    `!k:num->A->bool raw handler l a.
    lh_all_prefix_facts k raw handler l /\ lh_prefix_facts k raw handler (APPEND l [a])
    ==> lh_all_prefix_facts k raw handler (APPEND l [a])`;
  lh_check "LH_PREFIX_COMPARISON" LH_PREFIX_COMPARISON
    `!k:num->A->bool raw next limit l m r cap fs ks hits wide vs packs out q roots bundles.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    let u = lh_comparison_table k w e m r cap fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs ks q in
    lh_prefix_ready k raw handler limit l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles
    ==> lh_fresh e (lh_names wide) /\ lh_agrees (lh_vocab e) w u /\
        lh_live k (APPEND e (lh_permit r (lh_headers m wide))) u`;
  lh_check "LH_WATCHED_HISTORY" LH_WATCHED_HISTORY
    `!k:num->A->bool raw next limit l m r cap fs ks hits wide vs packs out q roots bundles P d.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_all_prefix_facts k raw handler l /\
    lh_frozen_bank k w e P /\ lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles
    ==> lh_watched_block k raw next l m r cap fs ks hits wide vs q d`;
  lh_check "LH_OBSERVED_HISTORY" LH_OBSERVED_HISTORY
    `!k:num->A->bool raw next limit l.
    let handler = lh_with_roots k next in
    lh_prefix_ready k raw handler limit l /\ lh_all_prefix_facts k raw handler l
    ==> lh_observed_prefix k raw next l`;
  lh_check "LH_PREDICATES_FROM_PREFIXES" LH_PREDICATES_FROM_PREFIXES
    `!k:num->A->bool raw next limit l.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_all_prefix_facts k raw handler l
    ==> lh_earlier_predicates k raw handler l /\ lh_predicate_complete k w e`;
  lh_check "LH_BLOCK_FROM_PREFIXES" LH_BLOCK_FROM_PREFIXES
    `!k:num->A->bool raw next limit history a m fs ks hits wide vs packs.
    let handler = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    let e = lh_record_run [] history and w = lh_prefix_table k raw handler history in
    let after = APPEND history [a] in
    let env = lh_record_run [] after and pub = lh_prefix_table k raw handler after in
    lh_prefix_ready k raw handler limit history /\ lh_all_prefix_facts k raw handler history /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a)
    ==> lh_predicate_complete k w e /\ lh_all_prefix_facts k raw handler after /\
        lh_block_restored k w e a m fs ks hits wide vs /\
        lh_prefix_ready k raw handler limit after /\ lh_live k env pub /\ lh_indexed env /\
        lh_agrees (lh_vocab e) w pub /\ lh_same_keys e env /\ lh_ctor_data k pub env /\
        lh_prior_uses k pub env /\ lh_extension_data k e w env pub /\
        (!caller n r cap. lh_agrees (lh_vocab env) pub caller ==>
          lh_installed_nodes k caller env env n r cap /\ lh_installed_peers k caller env n r cap)`;
  lh_check "LH_INITIAL_PREFIX_FACTS" LH_INITIAL_PREFIX_FACTS
    `!k:num->A->bool raw handler limit.
    oc_sizes k ==> lh_prefix_ready k raw handler limit [] /\ lh_all_prefix_facts k raw handler []`;
  lh_check "LH_PEERS_RAW" LH_PEERS_RAW
    `!k:num->A->bool raw other next. lh_with_peers k raw next = lh_with_peers k other next`;
  lh_check "LH_NO_NEW_BLOCKS" LH_NO_NEW_BLOCKS
    `!k:num->A->bool e w out y.
    lh_prepared e /\ lh_indexed e /\ lh_same_keys e out /\ lh_vocab e SUBSET lh_vocab out /\
    lh_agrees (lh_vocab e) w y /\ lh_ctor_data k w e /\
    (!n fs nr. MEM (lh_block n fs nr) out ==> MEM (lh_block n fs nr) e)
    ==> lh_ctor_data k y out`;
  lh_check "LH_ORDINARY_STATIC" LH_ORDINARY_STATIC
    `!e a limit.
    lh_step_check lh_catalog limit e a /\ lh_plain_record a
    ==> lh_static e (lh_record_out e a)`;
  lh_check "LH_STATIC_FACTS" LH_STATIC_FACTS
    `!k:num->A->bool e w out v.
    lh_prepared e /\ lh_indexed e /\ lh_prepared out /\ lh_same_keys e out /\
    lh_vocab e SUBSET lh_vocab out /\ lh_agrees (lh_vocab e) w v /\ lh_static e out /\
    lh_ctor_data k w e /\ lh_prior_uses k w e
    ==> lh_ctor_data k v out /\ lh_prior_uses k v out`;
  lh_check "LH_REALIZED_EARLIER" LH_REALIZED_EARLIER
    `!k:num->A->bool raw handler limit xs ys.
    lh_realized_prefix k raw handler limit (APPEND xs ys)
    ==> lh_realized_prefix k raw handler limit xs`;
  lh_check "LH_REALIZED_HERE" LH_REALIZED_HERE
    `!k:num->A->bool raw handler limit l.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l
    ==> oc_sizes k /\ lh_live k e w /\ lh_prepared e /\ lh_indexed e /\
        lh_ctor_data k w e /\ lh_prior_uses k w e`;
  lh_check "LH_REALIZED_ADVANCE" LH_REALIZED_ADVANCE
    `!k:num->A->bool raw handler limit l a.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let out = lh_record_out e a and v = lh_advance k raw handler e w a in
    lh_realized_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\
    (~lh_plain_record a ==> lh_extension_data k e w out v) /\
    lh_ctor_data k v out /\ lh_prior_uses k v out
    ==> lh_realized_prefix k raw handler limit (APPEND l [a])`;
  lh_check "LH_HISTORY_ORDINARY" LH_HISTORY_ORDINARY
    `!k:num->A->bool raw handler limit l a.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\ lh_plain_record a
    ==> lh_realized_prefix k raw handler limit (APPEND l [a]) /\
        lh_agrees (lh_vocab e) w (lh_advance k raw handler e w a) /\
        lh_static e (lh_record_out e a) /\ lh_same_keys e (lh_record_out e a)`;
  lh_check "LH_BLOCK_HANDLER_AT" LH_BLOCK_HANDLER_AT
    `!k:num->A->bool raw next.
    lh_block_handler k next = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))`;
  lh_check "LH_HANDLER_OTHER" LH_HANDLER_OTHER
    `!k:num->A->bool next e w a. ~lh_inductive_record a
    ==> lh_block_handler k next e w a = next e w a`;
  lh_check "LH_INDUCTIVE_ADVANCE" LH_INDUCTIVE_ADVANCE
    `!k:num->A->bool raw next limit l a.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e a /\
    lh_inductive_record a /\ lh_agrees (lh_vocab e) w (next e w a)
    ==> lh_realized_prefix k raw handler limit (APPEND l [a]) /\
        lh_extension_data k e w (lh_record_out e a) (lh_advance k raw handler e w a)`;
  lh_check "LH_CORE_ADVANCE" LH_CORE_ADVANCE
    `!k:num->A->bool raw limit l a.
    let handler = lh_core_handler k in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\ (lh_plain_record a \/ lh_inductive_record a)
    ==> lh_realized_prefix k raw handler limit (APPEND l [a])`;
  lh_check "LH_CORE_RUN" LH_CORE_RUN
    `!l k:num->A->bool raw limit xs.
    let handler = lh_core_handler k in
    let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
    lh_realized_prefix k raw handler limit xs /\ lh_program lh_catalog limit e l /\
    lh_ax k raw handler e w l /\ ALL (\a. lh_plain_record a \/ lh_inductive_record a) l
    ==> lh_realized_prefix k raw handler limit (APPEND xs l)`;
  lh_check "LH_REALIZED_ELIM" LH_REALIZED_ELIM
    `!k:num->A->bool raw next limit l.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l
    ==> lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
        lh_predicate_complete k w e /\
        (!u m r cap. lh_agrees (lh_vocab e) w u ==>
           lh_installed_nodes k u e e m r cap /\ lh_installed_peers k u e m r cap) /\
        (!m r cap g x y t. lh_derives e m r cap (lh_eq g x y t) ==> lh_holds k w r g x y t)`;
  lh_check "LH_CORE_HISTORY_SOUND" LH_CORE_HISTORY_SOUND
    `!k:num->A->bool raw limit l.
    let handler = lh_core_handler k in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ax k raw handler [] (lh_initial k) l /\
    ALL (\a. lh_plain_record a \/ lh_inductive_record a) l
    ==> lh_realized_prefix k raw handler limit l /\ lh_live k e w /\
        lh_predicate_complete k w e /\
        (!m r cap g x y t. lh_derives e m r cap (lh_eq g x y t) ==> lh_holds k w r g x y t) /\
        (!xs ys. l = APPEND xs ys ==>
          lh_realized_prefix k raw handler limit xs /\
          lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs) w)`;;
