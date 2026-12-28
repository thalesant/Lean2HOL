(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PREDICATE_LOCAL; LH_OBSERVED_PREFIX; LH_PRIOR_EXPORT;
     LH_PREDICATE_CALL; LH_EARLIER_PREDICATE; LH_HISTORY_PREDICATE_CALL;
     LH_HISTORY_PREDICATE_LAWS; LH_HISTORY_PREDICATE; LH_PREDICATE_EMPTY;
     LH_PREFIX_PREDICATES; LH_PREDICATE_ADVANCE; LH_HISTORY_OWNER_LAWS;
     LH_HISTORY_CODES; LH_HISTORY_RESTORED; LH_HISTORY_BLOCK] in
  if List.length results <> 15 || List.length (List.sort_uniq compare results) <> 15
  then failwith "stage 14 history_block inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 history_block result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PRIOR_EXPORT" LH_PRIOR_EXPORT
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out.
    lh_predicate_complete k w e /\ lh_install e m r cap fs ks hits wide vs packs out
    ==> lh_predicate_local k w e m r cap fs wide vs`;
  lh_check "LH_PREDICATE_CALL" LH_PREDICATE_CALL
    `!k:num->A->bool y old b bound fs wide vs v w sigs m r cap ps h d us qs u f js.
    let xs = MAP (lh_eval k v r d) qs and l = lh_leval r h in
    lh_predicate_local k y old (LENGTH us) b bound fs wide vs /\
    lh_check_families old (LENGTH us) b bound fs (lh_pars (HD fs)) (lh_height (HD fs)) /\
    lh_agrees (lh_vocab (APPEND old (lh_permit b (lh_headers (LENGTH us) fs))))
      (lh_root_table k y old (LENGTH us) b bound fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs) w /\
    lh_walk_fields k y b (\j. lh_star k) (lh_pars (HD fs)) xs u /\
    lh_walk_fields k y b (\j. lh_star k) (lh_pars f) xs u /\
    MEM f fs /\ lh_index_spine k (lh_eval k y b) u (lh_indices f) js /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\ l = 0 /\
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) v w /\
    lh_k52 sigs m r cap ps us qs f /\ lh_q1 r h (lh_special ps us qs f)
    ==> lh_local_predicate k js
          (lh_ctor_meanings k w (lh_leval r o lh_actuals us) (lh_eval k w r d o lh_feed lh_var qs) f)
          (lh_run_args k (lh_eval k w r d (lh_call (lh_name f) us qs)) js)`;
  lh_check "LH_EARLIER_PREDICATE" LH_EARLIER_PREDICATE
    `!k:num->A->bool raw next cap xs a ys fs v w sigs m r bound ps h us qs d f js.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let level = lh_leval r h in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab (lh_record_run [] l)) (lh_prefix_table k raw handler l) w /\
    lh_same_keys (lh_record_run [] l) sigs /\ lh_prepared sigs /\ lh_agrees (lh_vocab sigs) v w /\
    lh_predicate_complete k y old /\ lh_owner_at k v r ps d fs us qs old y a /\
    (!g. MEM g fs ==> lh_k52 sigs m r bound ps us qs g) /\
    MEM f fs /\ lh_q1 r h (lh_special ps us qs f) /\ level = 0 /\
    lh_index_spine k (lh_eval k v r) d (lh_indices (lh_special ps us qs f)) js
    ==> lh_local_predicate k js
          (lh_ctor_meanings k w (lh_leval r o lh_actuals us) (lh_eval k w r d o lh_feed lh_var qs) f)
          (lh_run_args k (lh_eval k w r d (lh_call (lh_name f) us qs)) js)`;
  lh_check "LH_HISTORY_PREDICATE_CALL" LH_HISTORY_PREDICATE_CALL
    `!k:num->A->bool raw next cap l fs v w sigs m r bound ps h us qs d f js.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let level = lh_leval r h in
    lh_prefix_ready k raw handler cap l /\
    lh_earlier_predicates k raw handler l /\
    lh_agrees (lh_vocab e) (lh_prefix_table k raw handler l) w /\
    lh_same_keys e sigs /\ lh_live k sigs v /\ lh_agrees (lh_vocab sigs) v w /\
    lh_agrees (lh_vocab e) (lh_prefix_table k raw handler l) v /\
    lh_fits k v r ps d /\ lh_copy_guards e sigs m r bound ps h (lh_nested fs us qs) /\
    MEM f fs /\ level = 0 /\
    lh_index_spine k (lh_eval k v r) d (lh_indices (lh_special ps us qs f)) js
    ==> lh_local_predicate k js
          (lh_ctor_meanings k w (lh_leval r o lh_actuals us) (lh_eval k w r d o lh_feed lh_var qs) f)
          (lh_run_args k (lh_eval k w r d (lh_call (lh_name f) us qs)) js)`;
  lh_check "LH_HISTORY_PREDICATE_LAWS" LH_HISTORY_PREDICATE_LAWS
    `!k:num->A->bool raw next cap l m r bound gs keys hits wide vs packs out q roots bundles xs d.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let y = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD gs) and h = lh_height (HD gs) in
    let v = lh_root_table k y e m r bound gs wide ps h vs in
    let w = lh_comparison_table k y e m r bound gs wide ps h vs keys q in
    let level = lh_leval r h in
    lh_prefix_ready k raw handler cap l /\
    lh_earlier_predicates k raw handler l /\
    lh_install e m r bound gs keys hits wide vs packs out /\
    lh_renaming e m gs ps keys hits wide q roots bundles /\
    lh_walk_fields k y r (\j. lh_star k) ps xs d /\ level = 0
    ==> !z. lh_index_domain k y r d wide z /\ LENGTH gs <= FST z ==>
       lh_local_predicate k (SND z)
          (lh_owner_meanings k w r d (EL (FST z) vs)) (lh_public_code k w r d vs z)`;
  lh_check "LH_HISTORY_PREDICATE" LH_HISTORY_PREDICATE
    `!k:num->A->bool raw next limit l m r cap fs ks hits wide vs packs out q roots bundles zs d.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\
    lh_earlier_predicates k raw handler l /\
    lh_observed_block k raw next l m r cap fs ks hits wide vs q d /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) (lh_pars (HD fs)) zs d /\ lh_leval r (lh_height (HD fs)) = 0
    ==> lh_predicate_at k w e m r cap fs ks wide vs q zs d`;
  lh_check "LH_PREDICATE_EMPTY" LH_PREDICATE_EMPTY
    `!k:num->A->bool raw next.
      lh_earlier_predicates k raw (lh_with_roots k next) [] /\
      lh_observed_prefix k raw next []`;
  lh_check "LH_PREFIX_PREDICATES" LH_PREFIX_PREDICATES
    `!k:num->A->bool raw next limit l.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\
    lh_earlier_predicates k raw handler l /\ lh_observed_prefix k raw next l
    ==> lh_predicate_complete k w e`;
  lh_check "LH_PREDICATE_ADVANCE" LH_PREDICATE_ADVANCE
    `!k:num->A->bool raw handler l a.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_earlier_predicates k raw handler l /\ lh_ctor_data k w e /\ lh_predicate_complete k w e
    ==> lh_earlier_predicates k raw handler (APPEND l [a])`;
  lh_check "LH_HISTORY_OWNER_LAWS" LH_HISTORY_OWNER_LAWS
    `!k:num->A->bool raw next limit history m r cap fs ks hits wide vs packs out f y.
    let handler = lh_with_roots k next and e = lh_record_run [] history in
    let w = lh_prefix_table k raw handler history in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    lh_prefix_ready k raw handler limit history /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_predicate_complete k w e /\ MEM f fs /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
    ==> lh_owner_laws k w y m r ps h f`;
  lh_check "LH_HISTORY_CODES" LH_HISTORY_CODES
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
    lh_predicate_complete k w e
    ==> !z. lh_index_domain k w r d wide z ==>
        lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z`;
  lh_check "LH_HISTORY_RESTORED" LH_HISTORY_RESTORED
    `!k:num->A->bool raw next limit history a m fs ks hits wide vs packs.
    let handler = lh_with_roots k next and e = lh_record_run [] history in
    let w = lh_prefix_table k raw handler history in
    lh_prefix_ready k raw handler limit history /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_predicate_complete k w e
    ==> lh_block_restored k w e a m fs ks hits wide vs`;
  lh_check "LH_HISTORY_BLOCK" LH_HISTORY_BLOCK
    `!k:num->A->bool raw next limit history a m fs ks hits wide vs packs.
    let handler = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    let e = lh_record_run [] history and w = lh_prefix_table k raw handler history in
    let after = APPEND history [a] in
    let env = lh_record_run [] after and pub = lh_prefix_table k raw handler after in
    lh_prefix_ready k raw handler limit history /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\
    lh_earlier_predicates k raw handler history /\
    lh_observed_prefix k raw (lh_with_ctors k (lh_with_peers k raw next)) history
    ==> lh_predicate_complete k w e /\ lh_earlier_predicates k raw handler after /\
        lh_block_restored k w e a m fs ks hits wide vs /\
        lh_prefix_ready k raw handler limit after /\ lh_live k env pub /\ lh_indexed env /\
        lh_agrees (lh_vocab e) w pub /\ lh_same_keys e env /\ lh_ctor_data k pub env /\
        lh_prior_uses k pub env /\ lh_extension_data k e w env pub /\
        (!caller n r cap. lh_agrees (lh_vocab env) pub caller ==>
          lh_installed_nodes k caller env env n r cap /\ lh_installed_peers k caller env n r cap)`;;
