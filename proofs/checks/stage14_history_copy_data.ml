(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PRIOR_AT; LH_PREDICATE_AT; LH_PREDICATE_COMPLETE;
     LH_OBSERVED_BLOCK; LH_EARLIER_PREDICATES; LH_ORIGINAL_SPECIALIZATION;
     LH_ORIGINAL_TRUTH; LH_PRIOR_COORDINATE; LH_COPIED_DOMAIN;
     LH_ALL_PRIOR; LH_LINK_PRIOR; LH_HISTORY_PRIOR;
     LH_PRIOR_OWNER; LH_HISTORY_PRIOR_BLOCKS; LH_HISTORY_COPY_DATA] in
  if List.length results <> 15 || List.length (List.sort_uniq compare results) <> 15
  then failwith "stage 14 history_copy_data inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 history_copy_data result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ORIGINAL_SPECIALIZATION" LH_ORIGINAL_SPECIALIZATION
    `!e us r cap fs ks hits wide vs packs out i qs.
    lh_install e (LENGTH us) r cap fs ks hits wide vs packs out /\
    i < LENGTH fs /\ LENGTH qs = LENGTH (lh_pars (HD fs))
    ==> lh_call (lh_name (EL i fs)) us qs =
         lh_sub (lh_feed lh_var qs) (lh_inst (lh_actuals us) (lh_catalogue_call vs i))`;
  lh_check "LH_ORIGINAL_TRUTH" LH_ORIGINAL_TRUTH
    `!k:num->A->bool y e m r cap fs ks hits wide vs packs out x d w i js.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k y e m r cap fs wide ps h vs in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let sys = lh_truth_rules k (lh_eval k y r) d (lh_row_range vs) rows (lh_row_index vs) result in
    oc_sizes k /\ lh_live k e y /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_walk_fields k y r (\j. lh_star k) ps x d /\ lh_leval r h = 0 /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v w /\
    i < LENGTH fs /\ lh_index_domain k y r d fs (i,js) /\
    lh_star k IN lh_el k (lh_run_args k (w (lh_global (lh_name (EL i fs)) (list_of_seq r m)) [])
       (APPEND x js))
    ==> (i,js) IN lh_generated sys`;
  lh_check "LH_PRIOR_COORDINATE" LH_PRIOR_COORDINATE
    `!k:num->A->bool y e m r cap fs ks hits wide vs packs out x d w b a us qs f.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k y e m r cap fs wide ps h vs in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let sys = lh_truth_rules k (lh_eval k y r) d (lh_row_range vs) rows (lh_row_index vs) result in
    oc_sizes k /\ lh_live k e y /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_walk_fields k y r (\j. lh_star k) ps x d /\ lh_leval r h = 0 /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v w /\
    MEM f fs /\ m = LENGTH us /\ list_of_seq r m = MAP (lh_leval b) us /\
    x = MAP (lh_eval k w b a) qs
    ==> ?i. i < LENGTH fs /\ EL i fs = f /\
        lh_call (lh_name f) us qs = lh_sub (lh_feed lh_var qs)
          (lh_inst (lh_actuals us) (lh_catalogue_call vs i)) /\
        (!js. lh_index_spine k (lh_eval k y r) d (lh_indices f) js /\
              lh_star k IN lh_el k
                (lh_run_args k (lh_eval k w b a (lh_call (lh_name f) us qs)) js)
              ==> (i,js) IN lh_generated sys)`;
  lh_check "LH_COPIED_DOMAIN" LH_COPIED_DOMAIN
    `!k:num->A->bool w v e m r cap wide ps h b f us qs y r0 x d.
    lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_check_families e m r cap wide ps h /\
    lh_indices (EL b wide) = lh_indices (lh_special ps us qs f) /\
    (!js. lh_index_spine k (lh_eval k v r) d (lh_indices (lh_special ps us qs f)) js <=>
          lh_index_spine k (lh_eval k y r0) x (lh_indices f) js)
    ==> !js. js IN lh_catalogue_domain k w r d wide b
              ==> lh_index_spine k (lh_eval k y r0) x (lh_indices f) js`;
  lh_check "LH_ALL_PRIOR" LH_ALL_PRIOR
    `!sys:(num,A,A list,A)lh_system copy D X P prefix rank.
    lh_prior_blocks sys copy D X P prefix rank <=>
    !j us qs b. copy b /\ lh_call j us qs = prefix b /\ ~(D b = {})
       ==> lh_prior_at sys copy D X P prefix rank b j us qs`;
  lh_check "LH_LINK_PRIOR" LH_LINK_PRIOR
    `!k:num->A->bool y e m r cap fs ks hits wide vs packs out x d w b a us qs f sys1 copy D X P prefix rank j names vs1.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k y e m r cap fs wide ps h vs in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let prev = lh_truth_rules k (lh_eval k y r) d (lh_row_range vs) rows (lh_row_index vs) result in
    oc_sizes k /\ lh_live k e y /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_walk_fields k y r (\j. lh_star k) ps x d /\ lh_leval r h = 0 /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v w /\
    MEM f fs /\ m = LENGTH us /\ list_of_seq r m = MAP (lh_leval b) us /\
    x = MAP (lh_eval k w b a) qs /\
    (!c. ~MEM c names ==> (rank:num->num) c < rank (lh_name f)) /\
    prefix j = lh_call (lh_name f) us qs /\ lh_address (EL j vs1) = (us,qs,f) /\
    (!js. js IN D j ==> lh_index_spine k (lh_eval k y r) d (lh_indices f) js) /\
    (!js. (j,js) IN P ==> lh_star k IN lh_el k (lh_public_code k w b a vs1 (j,js))) /\
    lh_replay_origins sys1 copy X P prefix names (lh_feed lh_var qs)
      (\i. lh_inst (lh_actuals us) (lh_catalogue_call vs i)) prev
    ==> lh_prior_at sys1 copy D X P prefix rank j (lh_name f) us qs`;
  lh_check "LH_HISTORY_PRIOR" LH_HISTORY_PRIOR
    `!k:num->A->bool raw next limit xs a ys m r cap fs ks hits wide vs packs out q roots bundles zs d
       gs us qs ks0 hits0 wide0 vs0 packs0 q0 roots0 bundles0 x f j.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let r0 = lh_select_levels old a (MAP (lh_leval r) us) and n = LENGTH us in
    let c = lh_select_cap old a and pars = lh_pars (HD gs) in
    let u0 = lh_comparison_table k y old n r0 c gs wide0 pars (lh_height (HD gs)) vs0 ks0 q0 in
    let exp0 = APPEND old (lh_permit r0 (lh_headers n wide0)) and ev0 = lh_eval k y r0 in
    let pick0 = lh_pick_row old exp0 n r0 c wide0 pars (lh_height (HD gs)) vs0 in
    let rows0 = FST o lh_at_row vs0 pick0 and result0 = SND o lh_at_row vs0 pick0 in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) and ev = lh_eval k w r in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let cs0 = lh_row_range vs0 and cs = lh_row_range vs in
    let prev = lh_truth_rules k ev0 x cs0 rows0 (lh_row_index vs0) result0 in
    let sys = lh_truth_rules k ev d cs rows (lh_row_index vs) result in
    let C0 = lh_written_at k u0 r0 x wide0 vs0 and C = lh_written_at k u r d wide vs in
    let copy = \i. ~(i < LENGTH fs) and pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | lh_index_domain k w r d wide z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    let s = lh_feed lh_var qs and rho = lh_actuals us in
    let names = lh_call_mask l fs (lh_name f) in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\ lh_ctor_data k y old /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ MEM (lh_nested gs us qs) ks /\
    FST a = lh_inductives n gs ks0 hits0 wide0 vs0 packs0 /\
    list_of_seq r0 n = MAP (lh_leval r) us /\
    lh_install old n r0 c gs ks0 hits0 wide0 vs0 packs0 (APPEND old (FST (SND a))) /\
    lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_walk_fields k y r0 (\t. lh_star k) pars (MAP (lh_eval k v r d) qs) x /\
    (!i. i < LENGTH qs ==> lh_eval k v r d (lh_feed lh_var qs i) = x i) /\
    lh_leval r h = 0 /\ (!j. j IN cs0 ==> lh_layout k ev0 (SUC c) x (rows0 j)) /\
    lh_predicate_presentation k ev0 x cs0 rows0 (lh_row_index vs0) result0 (lh_generated prev) C0 /\
    MEM f gs /\ j < LENGTH wide /\ lh_address (EL j vs) = (us,qs,f) /\
    lh_indices (EL j wide) = lh_indices (lh_special ps us qs f) /\
    (!js. lh_index_spine k (lh_eval k v r) d (lh_indices (lh_special ps us qs f)) js <=>
          lh_index_spine k (lh_eval k y r0) x (lh_indices f) js) /\
    lh_leval r0 (lh_height (HD gs)) = 0 /\
    lh_observed_copies k u0 u x r d s rho old n r0 c gs hits0 wide0 vs0 q0
        e m cap fs hits wide vs q names
    ==> lh_prior_at sys copy (lh_catalogue_domain k w r d wide) X P (lh_catalogue_prefix e wide vs)
          (lh_call_rank l fs) j (lh_name f) us qs`;
  lh_check "LH_PRIOR_OWNER" LH_PRIOR_OWNER
    `!k:num->A->bool raw next limit xs a ys m r cap fs ks hits wide vs packs out q roots bundles zs d
       gs us qs f j.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) and ev = lh_eval k w r in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let cs = lh_row_range vs in
    let sys = lh_truth_rules k ev d cs rows (lh_row_index vs) result in
    let copy = \i. ~(i < LENGTH fs) and pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | lh_index_domain k w r d wide z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\ lh_ctor_data k y old /\
    lh_predicate_complete k y old /\ lh_observed_block k raw next l m r cap fs ks hits wide vs q d /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ MEM (lh_nested gs us qs) ks /\
    lh_leval r h = 0 /\ MEM f gs /\ j < LENGTH wide /\ lh_address (EL j vs) = (us,qs,f) /\
    lh_indices (EL j wide) = lh_indices (lh_special ps us qs f) /\
    lh_owner_at k v r ps d gs us qs old y a
    ==> lh_prior_at sys copy (lh_catalogue_domain k w r d wide) X P (lh_catalogue_prefix e wide vs)
          (lh_call_rank l fs) j (lh_name f) us qs`;
  lh_check "LH_HISTORY_PRIOR_BLOCKS" LH_HISTORY_PRIOR_BLOCKS
    `!k:num->A->bool raw next limit l m r cap fs ks hits wide vs packs out q roots bundles zs d.
    let handler = lh_with_roots k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) and ev = lh_eval k w r in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let cs = lh_row_range vs in
    let sys = lh_truth_rules k ev d cs rows (lh_row_index vs) result in
    let copy = \i. ~(i < LENGTH fs) and pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | lh_index_domain k w r d wide z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\
    lh_earlier_predicates k raw handler l /\
    lh_observed_block k raw next l m r cap fs ks hits wide vs q d /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ lh_leval r h = 0
    ==> lh_prior_blocks sys copy (lh_catalogue_domain k w r d wide) X P
           (lh_catalogue_prefix e wide vs) (lh_call_rank l fs)`;
  lh_check "LH_HISTORY_COPY_DATA" LH_HISTORY_COPY_DATA
    `!k:num->A->bool raw next limit l m r cap fs ks hits wide vs packs out q roots bundles zs d.
    let handler = lh_with_roots k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) and ev = lh_eval k w r in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let cs = lh_row_range vs in
    let sys = lh_truth_rules k ev d cs rows (lh_row_index vs) result in
    let copy = \i. ~(i < LENGTH fs) and pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | lh_index_domain k w r d wide z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\
    lh_earlier_predicates k raw handler l /\
    lh_observed_block k raw next l m r cap fs ks hits wide vs q d /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ lh_leval r h = 0
    ==> lh_copy_data k sys copy X P`;;
