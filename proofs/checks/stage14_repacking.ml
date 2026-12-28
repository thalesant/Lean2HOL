(* Audit every closed result and compare each proved statement. *)
let () =
  let results =
    [LH_ROUTE_AGREEMENT; LH_BEFORE_FIELD; LH_SKIP_CHILD; LH_BRANCH_TRACE; LH_MARKED_ROW;
     LH_INSTALLED_BRANCH; LH_PREDICATE_PRESENTATION; LH_PRESENT_WRITTEN;
     LH_APPLIED_FIELDS; LH_FIELDS_APPLY; LH_MATCHED_REPLAY; LH_INSTALLED_PRESENTATION] in
  if List.length results <> 12 || List.length (List.sort_uniq compare results) <> 12
  then failwith "Stage 14 repacking inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 repacking result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ROUTE_AGREEMENT" LH_ROUTE_AGREEMENT
    `!ds ts s r k:num->A->bool w v.
    lh_agrees s w v /\ ALL (lh_reads s r) ds /\ ALL (lh_reads s r) ts
    ==> !d b. lh_input_route k (lh_eval k w r) d ds ts b =
              lh_input_route k (lh_eval k v r) d ds ts b`;
  lh_check "LH_SKIP_CHILD" LH_SKIP_CHILD
    `!x:A d u:num->num. lh_push x d o (SUC o u) = d o u`;
  lh_check "LH_BRANCH_TRACE" LH_BRANCH_TRACE
    `!zs k:num->A->bool w e m r cap q fs ps h g c u own js ss slots rs d ys endd
          shape n z i ds ts.
    lh_binders g /\ lh_fits k w r g d /\ lh_walk_fields k w r d zs ys endd /\
    lh_field_trace e m r cap (lh_derives e m r cap) q fs ps h g c u own js zs ss slots rs /\
    lh_match_given k slots shape ys /\
    lh_branch_at k (d o u) slots shape n z i ds ts
    ==> n < LENGTH zs /\ ?g' c' u' f bs is.
         EL n zs = lh_assume f /\ lh_binders g' /\
         lh_fits k w r g' (lh_before_field d ys n) /\
         z = lh_before_field d ys n o u' /\
         lh_input_trace e m r cap (lh_derives e m r cap) q fs ps h g' c' u' f bs i is ds ts`;
  lh_check "LH_MARKED_ROW" LH_MARKED_ROW
    `!k:num->A->bool w v e exp m r cap fs ps h own js zs ss slots rs d shape ys endd
     N J G label n z i ds ts.
    oc_sizes k /\ lh_agrees (lh_vocab e) w v /\ lh_known e r (lh_derives e m r cap) /\
    lh_realization k v exp m r cap /\ lh_marked_scope k v exp m r cap fs ps N J G label /\
    lh_binders ps /\ lh_fits k v r ps d /\ lh_walk_fields k v r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
       fs ps h ps ps I own js zs ss slots rs /\
    lh_match_given k slots shape ys /\ lh_branch_at k d slots shape n z i ds ts
    ==> n < LENGTH zs /\ ?f l. EL n zs = lh_assume f /\
         lh_exposure k v r N J G (lh_before_field d ys n) (\j. {}) f
             (lh_input_route k (lh_eval k w r) z ds ts (label i)) l`;
  lh_check "LH_INSTALLED_BRANCH" LH_INSTALLED_BRANCH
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
        lh_marked_scope k v exp m r cap wide ps N J G label
        ==> !shape ys endd n u i ds ts.
          lh_walk_fields k v r d fields ys endd /\ lh_match_given k slots shape ys /\
          lh_branch_at k d slots shape n u i ds ts
          ==> n < LENGTH fields /\ ?f l. EL n fields = lh_assume f /\
               lh_exposure k v r N J G (lh_before_field d ys n) (\j. {}) f
                 (lh_input_route k ev u ds ts (label i)) l`;
  lh_check "LH_PRESENT_WRITTEN" LH_PRESENT_WRITTEN
    `!k:num->A->bool w v e exp m r cap wide ps h vs d code Z.
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap wide ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m wide ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\
    (!q. lh_prp k (q IN Z) = code q)
    ==> lh_predicate_presentation k ev d (lh_row_range vs) rows (lh_row_index vs)
          result Z (lh_written_at k v r d wide vs)`;
  lh_check "LH_APPLIED_FIELDS" LH_APPLIED_FIELDS
    `!k:num->A->bool v d cs rows owner result C l w.
    let old = lh_truth_rules k v d cs rows owner result in
    oc_sizes k /\ 0 < l /\ (!j. j IN cs ==> lh_layout k v l d (rows j)) /\
    lh_predicate_presentation k v d cs rows owner result (lh_generated old) C /\
    lh_applicable old w
    ==> lh_row_number k w IN cs /\ ?ys.
         C (lh_out old w) (lh_row_number k w) ys /\
         lh_match_given k (rows (lh_row_number k w)) (SND (lh_unpair k w)) ys /\
         lh_field_tuple k (rows (lh_row_number k w)) ys = SND (lh_unpair k w)`;
  lh_check "LH_FIELDS_APPLY" LH_FIELDS_APPLY
    `!k:num->A->bool v d cs rows owner result Z C l j q ys.
    oc_sizes k /\ 0 < l /\ (!a. a IN cs ==> lh_layout k v l d (rows a)) /\
    lh_predicate_presentation k v d cs rows owner result Z C /\ j IN cs /\ C q j ys
    ==> let x = lh_field_tuple k (rows j) ys in
        let w = lh_pair k (lh_nat k j) x in
        let sys = lh_truth_rules k v d cs rows owner result in
        lh_row_number k w = j /\ SND (lh_unpair k w) = x /\
        x IN lh_choices k v d (rows j) /\ lh_enabled sys w /\
        lh_out sys w = q /\ lh_needs sys w Z`;
  lh_check "LH_MATCHED_REPLAY" LH_MATCHED_REPLAY
    `!k:num->A->bool v0 d0 cs0 rows0 owner0 result0 C0 l0 v d cs rows owner result C l
     c X P prefix names s W.
    let old = lh_truth_rules k v0 d0 cs0 rows0 owner0 result0 in
    let sys = lh_truth_rules k v d cs rows owner result in
    oc_sizes k /\ 0 < l0 /\ (!j. j IN cs0 ==> lh_layout k v0 l0 d0 (rows0 j)) /\
    lh_predicate_presentation k v0 d0 cs0 rows0 owner0 result0 (lh_generated old) C0 /\
    0 < l /\ (!j. j IN cs ==> lh_layout k v l d (rows j)) /\
    lh_predicate_presentation k v d cs rows owner result (lh_mix c X P) C /\
    (!w b ys.
       lh_applicable old w /\ c b /\ prefix b = lh_sub s (W (FST (lh_out old w))) /\
       lh_row_number k w IN cs0 /\ C0 (lh_out old w) (lh_row_number k w) ys /\
       lh_match_given k (rows0 (lh_row_number k w)) (SND (lh_unpair k w)) ys /\
       lh_field_tuple k (rows0 (lh_row_number k w)) ys = SND (lh_unpair k w)
       ==> ?j. j IN cs /\ C (b,SND (lh_out old w)) j ys /\
          (!n u i es ts.
             lh_branch_at k d (rows j) (lh_field_tuple k (rows j) ys) n u i es ts /\
             c i /\ ~(lh_samples k v u es = {})
             ==> lh_route_match k v0 d0 rows0 w names s W (prefix i) v u es ts))
    ==> lh_replay_rules k sys c X P prefix names s W old`;
  lh_check "LH_INSTALLED_PRESENTATION" LH_INSTALLED_PRESENTATION
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let sys = lh_truth_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result in
    let D = lh_index_domain k w r d wide and copy = \i. ~(i < LENGTH fs) in
    let pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | D z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_leval r h = 0
    ==> (!j. j IN lh_row_range vs ==> lh_layout k ev (SUC cap) d (rows j)) /\
        lh_predicate_presentation k ev d (lh_row_range vs) rows (lh_row_index vs)
            result (lh_mix copy X P) (lh_written_at k u r d wide vs)`;;
