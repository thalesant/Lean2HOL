(* Audit all results and compare every lemma with its expected conclusion. *)
let () =
  let results =
    [LH_SELECTED_SCOPE; LH_ALL_SELECTED; LH_SELECTED_END;
     LH_SELECTED_INPUT; LH_SELECTED_ROW; LH_SELECTED_BRANCH;
     LH_SELECTED_SAMPLE] in
  if List.length results <> 7 || List.length (List.sort_uniq compare results) <> 7
  then failwith "Stage 14 selected inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 selected result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ALL_SELECTED" LH_ALL_SELECTED
    `!k:num->A->bool w e m r cap fs ps N J G label i.
    lh_marked_scope k w e m r cap fs ps N J G label
    ==> lh_selected_scope k w e m r cap fs ps N J G label i`;
  lh_check "LH_SELECTED_END" LH_SELECTED_END
    `!k:num->A->bool w e m r cap fs ps N J G label q g c u i js a ts d x l.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_selected_scope k w e m r cap fs ps N J G label i /\ lh_binders g /\ lh_fits k w r g d /\
    lh_path (lh_derives e m r cap) g x a (lh_sort_tm l) /\
    lh_endpoint_trace e m r cap (lh_derives e m r cap) q fs ps g c u i js a ts
    ==> lh_exposure k w r N J G d (\j. {}) x
          (lh_input_route k (lh_eval k w r) (d o u) [] ts (label i)) 0`;
  lh_check "LH_SELECTED_INPUT" LH_SELECTED_INPUT
    `!bs k:num->A->bool w e m r cap fs ps N J G label q h g c u a i js ds ts d.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_selected_scope k w e m r cap fs ps N J G label i /\ lh_binders g /\ lh_fits k w r g d /\
    lh_input_trace e m r cap (lh_derives e m r cap) q fs ps h g c u a bs i js ds ts
    ==> lh_exposure k w r N J G d (\j. {}) a
          (lh_input_route k (lh_eval k w r) (d o u) ds ts (label i)) (LENGTH bs)`;
  lh_check "LH_SELECTED_ROW" LH_SELECTED_ROW
    `!k:num->A->bool w v e exp m r cap fs ps h own js zs ss slots rs d shape ys endd
     N J G label n z i ds ts.
    oc_sizes k /\ lh_agrees (lh_vocab e) w v /\ lh_known e r (lh_derives e m r cap) /\
    lh_realization k v exp m r cap /\ lh_selected_scope k v exp m r cap fs ps N J G label i /\
    lh_binders ps /\ lh_fits k v r ps d /\ lh_walk_fields k v r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
       fs ps h ps ps I own js zs ss slots rs /\
    lh_match_given k slots shape ys /\ lh_branch_at k d slots shape n z i ds ts
    ==> n < LENGTH zs /\ ?f l. EL n zs = lh_assume f /\
         lh_exposure k v r N J G (lh_before_field d ys n) (\j. {}) f
             (lh_input_route k (lh_eval k w r) z ds ts (label i)) l`;
  lh_check "LH_SELECTED_BRANCH" LH_SELECTED_BRANCH
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d z N J G label.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) (lh_pars (HD fs)) xs d /\ z IN lh_row_range vs
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        let exp = APPEND e (lh_permit r (lh_headers m wide)) in
        let pick = lh_pick_row e exp m r cap wide ps h vs in
        let slots = FST (lh_at_row vs pick z) and ev = lh_eval k w r in
        let fields = lh_fields (EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide))) in
        !shape ys endd n u i ds ts.
          lh_selected_scope k v exp m r cap wide ps N J G label i /\
          lh_walk_fields k v r d fields ys endd /\ lh_match_given k slots shape ys /\
          lh_branch_at k d slots shape n u i ds ts
          ==> n < LENGTH fields /\ ?f l. EL n fields = lh_assume f /\
               lh_exposure k v r N J G (lh_before_field d ys n) (\j. {}) f
                 (lh_input_route k ev u ds ts (label i)) l`;
  lh_check "LH_SELECTED_SAMPLE" LH_SELECTED_SAMPLE
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d z N J G label.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) (lh_pars (HD fs)) xs d /\ z IN lh_row_range vs
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        let exp = APPEND e (lh_permit r (lh_headers m wide)) in
        let pick = lh_pick_row e exp m r cap wide ps h vs in
        let slots = FST (lh_at_row vs pick z) and ev = lh_eval k w r in
        let fields = lh_fields (EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide))) in
        !shape ys endd n u i ds ts sample.
          lh_selected_scope k v exp m r cap wide ps N J G label i /\
          lh_walk_fields k v r d fields ys endd /\ lh_match_given k slots shape ys /\
          lh_branch_at k d slots shape n u i ds ts /\
          shape IN lh_choices k ev d slots /\ sample IN lh_samples k ev u ds
          ==> n < LENGTH fields /\ ?f inputs codes.
                EL n fields = lh_assume f /\ sample = lh_tuple k inputs /\
                ALL (lh_valid k) inputs /\
                lh_follow k (lh_notes k v r N J G (lh_before_field d ys n) (\j. {}) f)
                  inputs codes (label i) (MAP (ev (lh_extend_tuple k u sample)) ts)`;;
