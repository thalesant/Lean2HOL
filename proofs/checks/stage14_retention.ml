(* Audit every closed result and compare each proved statement. *)
let () =
  let results =
    [LH_DECODED_STEP; LH_DIRECT_DECODED_CASES; LH_RETAIN_ROWS; LH_RETAIN_STEPS; LH_RETAIN_POSITIVE;
     LH_RETAIN_PUBLIC; LH_NO_COPIES; LH_RETAIN_UNNESTED] in
  if List.length results <> 8 || List.length (List.sort_uniq compare results) <> 8
  then failwith "Stage 14 retention inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 retention result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_DECODED_STEP" LH_DECODED_STEP
    `!k:num->A->bool s:(I,A,A,W)lh_system c.
    (!q. lh_el k (c q) = lh_fiber s q)
    ==> !q z. z IN lh_el k (c q) <=> lh_gen_step s (lh_decoded k c) (q,z)`;
  lh_check "LH_DIRECT_DECODED_CASES" LH_DIRECT_DECODED_CASES
    `!k:num->A->bool h v d b tab cs rows owner result tag D c.
    let sys = lh_direct_rules k h v d b tab cs rows owner result tag in
    lh_direct_ready k h v d b tab cs rows /\
    lh_targets k v d cs rows owner result D /\
    (!q. c q IN lh_class k h /\ lh_el k (c q) = lh_fiber sys q)
    ==> !q z. D q ==> (z IN lh_el k (c q) <=>
         lh_from_rows k v d b cs rows owner result tag (lh_sequence k h v d b tab)
                      (lh_row_fields k v d rows c) q z)`;
  lh_check "LH_RETAIN_ROWS" LH_RETAIN_ROWS
    `!k:num->A->bool h v d b tab cs rows owner result tag D c prior.
    let sys = lh_direct_rules k h v d b tab cs rows owner result tag in
    lh_direct_ready k h v d b tab cs rows /\
    lh_targets k v d cs rows owner result D /\
    (!q. c q IN lh_class k h /\ lh_el k (c q) = lh_fiber sys q) /\
    (!j. j IN cs ==>
       (!q ys. prior q j ys ==>
           lh_field_tuple k (rows j) ys IN lh_choices k v d (rows j) /\
           lh_match_given k (rows j) (lh_field_tuple k (rows j) ys) ys /\
           q = lh_index_at v (lh_extend_tuple k d (lh_field_tuple k (rows j) ys))
                 (owner j) (result j)) /\
       (!x ys. x IN lh_choices k v d (rows j) ==>
          (lh_actual_fields k v d (rows j) 0 x (c o lh_port_target k v d (rows j) 0 x) ys <=>
           lh_match_given k (rows j) x ys /\
           prior (lh_index_at v (lh_extend_tuple k d x) (owner j) (result j)) j ys)))
    ==> !q z. D q ==> (z IN lh_el k (c q) <=>
        ?j ys. j IN cs /\ prior q j ys /\
           z = lh_node k (lh_tuple k
                 [b (FST q);lh_sequence k h v d b tab q;lh_nat k (tag j)]) ys)`;
  lh_check "LH_RETAIN_STEPS" LH_RETAIN_STEPS
    `!k:num->A->bool h v d b tab D c desc w r wide q.
    oc_sizes k /\ 0 < h /\ lh_presents k h v d b tab /\
    (!i. D i ==> lh_track k h (b (FST i)) (desc i)
       (\n. lh_level_view k h v d b tab n i) (c i)) /\
    ALL (lh_first_legal k v d D) (tab (FST q)) /\
    (!n. MAP (lh_seen k v d c n) (tab (FST q)) =
         MAP (\a. lh_written_view k w r d n (lh_fields a)) (lh_ctors (EL (FST q) wide)))
    ==> lh_written_steps k w r d wide h b (lh_level_view k h v d b tab) q`;
  lh_check "LH_RETAIN_POSITIVE" LH_RETAIN_POSITIVE
    `!k:num->A->bool w v e exp m r cap wide ps h vs d args.
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs and tab = lh_ordered_table wide (\i j. FST (pick i j)) in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let t = lh_level_view k l ev d b tab in
    let desc = lh_original_desc k l b args in
    let code = lh_direct_header k l ev d b tab (lh_row_range vs) rows
                      (lh_row_index vs) result (lh_row_tag vs) desc in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k w e m r cap /\ lh_realization k v e m r cap /\
    lh_realization k v exp m r cap /\ lh_check_families e m r cap wide ps h /\
    lh_fits k w r ps d /\ lh_fits k v r ps d /\ lh_completes k v r m wide ps d code /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ 0 < l
    ==> !q. D q ==>
      lh_track k l (b (FST q)) (desc q) (\n. t n q) (code q) /\
      lh_written_steps k v r d wide l b t q /\
      lh_written_cases k v r d wide vs b code t q`;
  lh_check "LH_RETAIN_PUBLIC" LH_RETAIN_PUBLIC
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
    ==> ?a. !z. D z ==>
         lh_track k l (b (FST z)) (lh_original_desc k l b args z) (\n. a n z) (pub z) /\
         lh_written_steps k u r d wide l b a z /\
         lh_written_cases k u r d wide vs b pub a z`;
  lh_check "LH_NO_COPIES" LH_NO_COPIES
    `!e m fs ps hits wide q roots bundles.
    lh_renaming e m fs ps [] hits wide q roots bundles ==> LENGTH wide = LENGTH fs`;
  lh_check "LH_RETAIN_UNNESTED" LH_RETAIN_UNNESTED
    `!k:num->A->bool w e m r cap fs hits wide vs packs out xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs in
    let args = \i. MAP (lh_eval k v r d) (lh_fixed_args (EL i vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs [] hits wide vs packs out /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ 0 < l
    ==> ?q roots bundles a.
         let u = lh_comparison_table k w e m r cap fs wide ps h vs [] q in
         let pub = lh_public_code k u r d vs in
         lh_renaming e m fs ps [] hits wide q roots bundles /\
         (!z. D z ==>
            lh_track k l (b (FST z)) (lh_original_desc k l b args z) (\n. a n z) (pub z) /\
            lh_written_steps k u r d wide l b a z /\
            lh_written_cases k u r d wide vs b pub a z)`;;
