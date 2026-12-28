(* Audit all results and compare every lemma with its expected conclusion. *)
let () =
  let results =
    [LH_DATA_COMPLETE; LH_EARLIER_DATA; LH_HISTORY_CALL;
     LH_CALL_SITE; LH_HISTORY_COPY_LAWS; LH_DATA_RESTORE;
     LH_DATA_STEP; LH_HISTORY_POSITIVE; LH_POSITIVE_RESTORED] in
  if List.length results <> 9 || List.length (List.sort_uniq compare results) <> 9
  then failwith "Stage 14 positive_history inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 positive_history result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_EARLIER_DATA" LH_EARLIER_DATA
    `!k:num->A->bool raw next cap xs a ys fs v w sigs m r bound ps h us qs d f js.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let level = lh_leval r h in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab (lh_record_run [] l)) (lh_prefix_table k raw handler l) w /\
    lh_same_keys (lh_record_run [] l) sigs /\ lh_prepared sigs /\ lh_agrees (lh_vocab sigs) v w /\
    lh_data_complete k y old /\ lh_owner_at k v r ps d fs us qs old y a /\
    (!g. MEM g fs ==> lh_k52 sigs m r bound ps us qs g) /\
    MEM f fs /\ lh_q1 r h (lh_special ps us qs f) /\ 0 < level /\
    lh_index_spine k (lh_eval k v r) d (lh_indices (lh_special ps us qs f)) js
    ==> ?t. lh_local_laws k level (lh_family k (lh_name f) (MAP (lh_leval r) us) 0 level)
          (MAP (lh_eval k v r d) qs) js
          (lh_ctor_meanings k w (lh_leval r o lh_actuals us) (lh_eval k w r d o lh_feed lh_var qs) f)
          (lh_run_args k (lh_eval k w r d (lh_call (lh_name f) us qs)) js) t`;
  lh_check "LH_HISTORY_CALL" LH_HISTORY_CALL
    `!k:num->A->bool raw next cap l fs v w sigs m r bound ps h us qs d f js.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let level = lh_leval r h in
    lh_prefix_ready k raw handler cap l /\
    (!xs. LENGTH xs < LENGTH l /\ lh_prefix_ready k raw handler cap xs
          ==> lh_data_complete k (lh_prefix_table k raw handler xs) (lh_record_run [] xs)) /\
    lh_agrees (lh_vocab e) (lh_prefix_table k raw handler l) w /\
    lh_same_keys e sigs /\ lh_live k sigs v /\ lh_agrees (lh_vocab sigs) v w /\
    lh_agrees (lh_vocab e) (lh_prefix_table k raw handler l) v /\
    lh_fits k v r ps d /\ lh_copy_guards e sigs m r bound ps h (lh_nested fs us qs) /\
    MEM f fs /\ 0 < level /\
    lh_index_spine k (lh_eval k v r) d (lh_indices (lh_special ps us qs f)) js
    ==> ?t. lh_local_laws k level (lh_family k (lh_name f) (MAP (lh_leval r) us) 0 level)
          (MAP (lh_eval k v r d) qs) js
          (lh_ctor_meanings k w (lh_leval r o lh_actuals us) (lh_eval k w r d o lh_feed lh_var qs) f)
          (lh_run_args k (lh_eval k w r d (lh_call (lh_name f) us qs)) js) t`;
  lh_check "LH_CALL_SITE" LH_CALL_SITE
    `!k:num->A->bool y e v m r bound gs keys hits wide vs packs out q roots bundles d z.
    let ps = lh_pars (HD gs) and h = lh_height (HD gs) in
    lh_prepared e /\ lh_agrees (lh_vocab e) y v /\
    lh_install e m r bound gs keys hits wide vs packs out /\
    lh_renaming e m gs ps keys hits wide q roots bundles /\
    lh_index_domain k y r d wide z /\ LENGTH gs <= FST z
    ==> ?fs us qs f. lh_address (EL (FST z) vs) = (us,qs,f) /\ MEM f fs /\
          lh_copy_guards e (APPEND e (lh_permit r (lh_headers m gs))) m r bound ps h
              (lh_nested fs us qs) /\
          lh_index_spine k (lh_eval k v r) d (lh_indices (lh_special ps us qs f)) (SND z)`;
  lh_check "LH_HISTORY_COPY_LAWS" LH_HISTORY_COPY_LAWS
    `!k:num->A->bool raw next cap l m r bound gs keys hits wide vs packs out q roots bundles xs d.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let y = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD gs) and h = lh_height (HD gs) in
    let v = lh_root_table k y e m r bound gs wide ps h vs in
    let w = lh_comparison_table k y e m r bound gs wide ps h vs keys q in
    let level = lh_leval r h in
    lh_prefix_ready k raw handler cap l /\
    (!j. LENGTH j < LENGTH l /\ lh_prefix_ready k raw handler cap j
         ==> lh_data_complete k (lh_prefix_table k raw handler j) (lh_record_run [] j)) /\
    lh_install e m r bound gs keys hits wide vs packs out /\
    lh_renaming e m gs ps keys hits wide q roots bundles /\
    lh_walk_fields k y r (\j. lh_star k) ps xs d /\ 0 < level
    ==> !z. lh_index_domain k y r d wide z /\ LENGTH gs <= FST z ==>
       ?a. lh_local_laws k level (lh_original_label k level r vs (FST z))
          (MAP (lh_eval k v r d) (lh_fixed_args (EL (FST z) vs))) (SND z)
          (lh_owner_meanings k w r d (EL (FST z) vs)) (lh_public_code k w r d vs z) a`;
  lh_check "LH_DATA_RESTORE" LH_DATA_RESTORE
    `!k:num->A->bool raw next limit history m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let handler = lh_with_roots k next and e = lh_record_run [] history in
    let w = lh_prefix_table k raw handler history in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let pub = lh_public_code k u r d vs in
    lh_prefix_ready k raw handler limit history /\
    (!j. LENGTH j < LENGTH history /\ lh_prefix_ready k raw handler limit j
         ==> lh_data_complete k (lh_prefix_table k raw handler j) (lh_record_run [] j)) /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ 0 < l
    ==> (!z. D z ==> lh_descriptor_code k w v e m r cap wide ps h vs d z = pub z) /\
    (!f js y. MEM f fs /\ lh_index_spine k (lh_eval k w r) d (lh_indices f) js /\
      lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
       ==> ?a. lh_local_laws k l (lh_family k (lh_name f) (list_of_seq r m) 0 l)
            xs js (lh_ctor_meanings k y r d f)
            (lh_run_args k (y (lh_global (lh_name f) (list_of_seq r m)) []) (APPEND xs js)) a)`;
  lh_check "LH_DATA_STEP" LH_DATA_STEP
    `!k:num->A->bool raw next limit history.
    let handler = lh_with_roots k next in
    lh_prefix_ready k raw handler limit history /\
    (!j. LENGTH j < LENGTH history /\ lh_prefix_ready k raw handler limit j
         ==> lh_data_complete k (lh_prefix_table k raw handler j) (lh_record_run [] j))
    ==> lh_data_complete k (lh_prefix_table k raw handler history) (lh_record_run [] history)`;
  lh_check "LH_HISTORY_POSITIVE" LH_HISTORY_POSITIVE
    `!k:num->A->bool raw next cap l.
    let handler = lh_with_roots k next in
    lh_prefix_ready k raw handler cap l
    ==> lh_data_complete k (lh_prefix_table k raw handler l) (lh_record_run [] l)`;
  lh_check "LH_POSITIVE_RESTORED" LH_POSITIVE_RESTORED
    `!k:num->A->bool raw next limit history m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let handler = lh_with_roots k next and e = lh_record_run [] history in
    let w = lh_prefix_table k raw handler history in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let pub = lh_public_code k u r d vs in
    lh_prefix_ready k raw handler limit history /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ 0 < l
    ==> (!z. D z ==> lh_descriptor_code k w v e m r cap wide ps h vs d z = pub z) /\
    (!f js y. MEM f fs /\ lh_index_spine k (lh_eval k w r) d (lh_indices f) js /\
      lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
       ==> ?a. lh_local_laws k l (lh_family k (lh_name f) (list_of_seq r m) 0 l)
            xs js (lh_ctor_meanings k y r d f)
            (lh_run_args k (y (lh_global (lh_name f) (list_of_seq r m)) []) (APPEND xs js)) a)`;;
