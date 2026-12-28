(* Audit every closed result and compare each proved statement. *)
let () =
  let results =
    [LH_ALONG_TRACE; LH_BRANCH_BACK; LH_INPUT_DOMAIN; LH_WRITTEN_VIEW; LH_FIRST_INPUT;
     LH_FIRST_FIELD; LH_WRITTEN_STEPS; LH_WRITTEN_TABLE; LH_WRITTEN_CASE; LH_REPACK_ROW;
     LH_WRITTEN_AT; LH_WRITTEN_CASES; LH_REPACK_ALL; LH_WRITTEN_PRIOR;
     LH_POSITIVE_COPIES; LH_PUBLIC_CODE; LH_PUBLIC_AT; LH_RESTORE_PUBLIC] in
  if List.length results <> 18 || List.length (List.sort_uniq compare results) <> 18
  then failwith "Stage 14 restoration inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 restoration result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ALONG_TRACE" LH_ALONG_TRACE
    `!bs k:num->A->bool w e exp m r cap p fs ps h g c u a i js ds ts d base.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k w r c d /\ lh_track_params ps base c d /\
    lh_input_trace exp m r cap p (lh_derives e m r cap) fs ps h g c u a bs i js ds ts
    ==> lh_along k (lh_eval k w r) d ds
         (\z. lh_index_domain k w r base fs (lh_index_at (lh_eval k w r) z i ts))`;
  lh_check "LH_BRANCH_BACK" LH_BRANCH_BACK
    `!ds s r k:num->A->bool w v. lh_agrees s w v /\ ALL (lh_reads s r) ds ==>
    !d f. lh_branch_pi k (lh_eval k w r) d ds f = lh_branch_pi k (lh_eval k v r) d ds f`;
  lh_check "LH_INPUT_DOMAIN" LH_INPUT_DOMAIN
    `!bs k:num->A->bool v e exp m r cap fs ps h g c u a i js ds ts d base code.
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap fs ps h /\
    lh_fits k v r g d /\ lh_fits k v r c (d o u) /\
    lh_track_params ps base c (d o u) /\ lh_full_params ps base (LENGTH g) d /\
    lh_completes k v r m fs ps base code /\
    lh_input_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
                   fs ps h g c u a bs i js ds ts
    ==> lh_eval k v r d a = lh_branch_pi k (lh_eval k v r) (d o u) ds
         (\z. code (lh_index_at (lh_eval k v r) z i ts))`;
  lh_check "LH_FIRST_INPUT" LH_FIRST_INPUT
    `!k:num->A->bool w v e exp m r cap fs ps h a bs i js ds ts d code.
    oc_sizes k /\ lh_agrees (lh_vocab e) w v /\ lh_known e r (lh_derives e m r cap) /\
    lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap fs ps h /\ lh_fits k v r ps d /\
    lh_completes k v r m fs ps d code /\
    lh_input_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
                   fs ps h ps ps I a bs i js ds ts
    ==> lh_eval k v r d a = lh_branch_pi k (lh_eval k w r) d ds
         (\z. code (lh_index_at (lh_eval k w r) z i ts))`;
  lh_check "LH_FIRST_FIELD" LH_FIRST_FIELD
    `!fields k:num->A->bool w v e exp m r cap fs ps h i js ss slots ts d code.
    oc_sizes k /\ lh_agrees (lh_vocab e) w v /\ lh_known e r (lh_derives e m r cap) /\
    lh_realization k w e m r cap /\ lh_realization k v e m r cap /\
    lh_realization k v exp m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k w r ps d /\ lh_fits k v r ps d /\ lh_completes k v r m fs ps d code /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
                   fs ps h ps ps I i js fields ss slots ts
    ==> lh_first_legal k (lh_eval k w r) d (lh_index_domain k w r d fs) slots /\
        (!n. lh_seen k (lh_eval k w r) d code n slots = lh_written_view k v r d n fields)`;
  lh_check "LH_WRITTEN_TABLE" LH_WRITTEN_TABLE
    `!k:num->A->bool w v e exp m r cap fs ps h vs d code i.
    oc_sizes k /\ lh_agrees (lh_vocab e) w v /\ lh_known e r (lh_derives e m r cap) /\
    lh_realization k w e m r cap /\ lh_realization k v e m r cap /\
    lh_realization k v exp m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k w r ps d /\ lh_fits k v r ps d /\ lh_completes k v r m fs ps d code /\
    lh_positive e exp m r cap fs ps h vs /\ i < LENGTH fs
    ==> let pick = lh_pick_row e exp m r cap fs ps h vs in
        let tab = lh_ordered_table fs (\i j. FST (pick i j)) in
        ALL (lh_first_legal k (lh_eval k w r) d (lh_index_domain k w r d fs)) (tab i) /\
        (!n. MAP (lh_seen k (lh_eval k w r) d code n) (tab i) =
             MAP (\c. lh_written_view k v r d n (lh_fields c)) (lh_ctors (EL i fs)))`;
  lh_check "LH_REPACK_ROW" LH_REPACK_ROW
    `!zs k:num->A->bool w v e exp m r cap fs ps h i js ss slots ts d code.
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap fs ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m fs ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
        fs ps h ps ps I i js zs ss slots ts
    ==> let ev = lh_eval k w r in
        (!q ys. lh_written_case k v r d zs i js q ys ==>
           lh_field_tuple k slots ys IN lh_choices k ev d slots /\
           lh_match_given k slots (lh_field_tuple k slots ys) ys /\
           q = lh_index_at ev (lh_extend_tuple k d (lh_field_tuple k slots ys)) i ts) /\
        (!x ys. x IN lh_choices k ev d slots ==>
          (lh_actual_fields k ev d slots 0 x (code o lh_port_target k ev d slots 0 x) ys <=>
           lh_match_given k slots x ys /\
           lh_written_case k v r d zs i js (lh_index_at ev (lh_extend_tuple k d x) i ts) ys))`;
  lh_check "LH_REPACK_ALL" LH_REPACK_ALL
    `!k:num->A->bool w v e exp m r cap wide ps h vs d code j.
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap wide ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m wide ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ j IN lh_row_range vs
    ==> let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
        let slots = FST (lh_at_row vs pick j) and ts = SND (lh_at_row vs pick j) in
        (!q ys. lh_written_at k v r d wide vs q j ys ==>
           lh_field_tuple k slots ys IN lh_choices k ev d slots /\
           lh_match_given k slots (lh_field_tuple k slots ys) ys /\
           q = lh_index_at ev (lh_extend_tuple k d (lh_field_tuple k slots ys)) (lh_row_index vs j) ts) /\
        (!x ys. x IN lh_choices k ev d slots ==>
          (lh_actual_fields k ev d slots 0 x (code o lh_port_target k ev d slots 0 x) ys <=>
           lh_match_given k slots x ys /\
           lh_written_at k v r d wide vs
              (lh_index_at ev (lh_extend_tuple k d x) (lh_row_index vs j) ts) j ys))`;
  lh_check "LH_WRITTEN_PRIOR" LH_WRITTEN_PRIOR
    `!k:num->A->bool w v e exp m r cap wide ps h vs d code b tab D C t.
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap wide ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m wide ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\
    lh_direct_ready k (lh_leval r h) ev d b tab (lh_row_range vs) rows /\
    (!q. D q /\ C q ==> lh_written_cases k v r d wide vs b code t q)
    ==> ?fields. lh_prior_rows k ev d b (lh_row_range vs) rows (lh_row_index vs)
                  result (lh_row_tag vs) D C code t fields`;
  lh_check "LH_POSITIVE_COPIES" LH_POSITIVE_COPIES
    `!k:num->A->bool w v e exp m r cap wide ps h vs d code args C t.
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs and tab = lh_ordered_table wide (\i j. FST (pick i j)) in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let desc = lh_original_desc k l b args in
    let direct = lh_direct_header k l ev d b tab (lh_row_range vs) rows
                      (lh_row_index vs) result (lh_row_tag vs) desc in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k w e m r cap /\ lh_realization k v e m r cap /\
    lh_realization k v exp m r cap /\ lh_check_families e m r cap wide ps h /\
    lh_fits k w r ps d /\ lh_fits k v r ps d /\ lh_completes k v r m wide ps d code /\
    (!q. code q IN lh_class k l) /\ lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ 0 < l /\
    (!q. D q /\ ~C q ==> code q = direct q) /\
    (!q. D q /\ C q ==>
      lh_track k l (b (FST q)) (desc q) (\n. t n q) (code q) /\
      lh_written_steps k v r d wide l b t q /\
      lh_written_cases k v r d wide vs b code t q)
    ==> !q. D q ==> direct q = code q /\
        (C q ==> lh_sequence k l ev d b tab q = lh_series k (\n. t n q))`;
  lh_check "LH_PUBLIC_AT" LH_PUBLIC_AT
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d
    ==> !z. lh_index_domain k w r d wide z ==>
            lh_loaded_code k u r m wide xs d c z = lh_public_code k u r d vs z`;
  lh_check "LH_RESTORE_PUBLIC" LH_RESTORE_PUBLIC
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d t.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs and pub = lh_public_code k u r d vs in
    let args = \i. MAP (lh_eval k v r d) (lh_fixed_args (EL i vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ 0 < l /\
    (!z. D z /\ LENGTH fs <= FST z ==>
         lh_track k l (b (FST z)) (lh_original_desc k l b args z) (\n. t n z) (pub z) /\
         lh_written_steps k u r d wide l b t z /\
         lh_written_cases k u r d wide vs b pub t z)
    ==> !z. D z ==>
        lh_descriptor_code k w v e m r cap wide ps h vs d z = pub z /\
        lh_el k (lh_expanded_code k w e m r cap wide ps h vs d z) = lh_el k (pub z)`;;
