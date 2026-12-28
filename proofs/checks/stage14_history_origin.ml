(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PARAMETER_NOTES; LH_RETURN_ROW; LH_TWIN_FIELDS;
     LH_ORIGIN_TABLES; LH_PARAMETER_FRAME; LH_RETURN_INPUT;
     LH_OBSERVED_ORIGIN; LH_EXPANDED_FIELDS_CTX; LH_RETURN_WALK;
     LH_INSTALLED_RETURN; LH_HISTORY_TWINS; LH_TWIN_ORIGIN;
     LH_HISTORY_ORIGIN] in
  if List.length results <> 13 || List.length (List.sort_uniq compare results) <> 13
  then failwith "stage 14 history_origin inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 history_origin result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PARAMETER_FRAME" LH_PARAMETER_FRAME
    `!k:num->A->bool w v r0 r ps x d N K H s.
    let h = lh_parameter_notes k v r N K H d s (LENGTH ps) in
    lh_binders ps /\ lh_fits k w r0 ps x /\
    (!i. i < LENGTH ps ==> x i = lh_eval k v r d (s i) /\
                lh_pure (lh_notes k v r N K H d (\j. {}) (s i)))
    ==> lh_paint_frame k w r0 N ps x ps x h /\
        (!i. i < LENGTH ps ==> x i = lh_eval k v r d (s i) /\
                h i = lh_notes k v r N K H d (\j. {}) (s i))`;
  lh_check "LH_RETURN_INPUT" LH_RETURN_INPUT
    `!k:num->A->bool w e m r cap fs ps x zs fields y coords rows owner result witness
       N J G h P g s W B tag count n f marked inputs cs is.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_return_row k w e m r cap fs ps x zs fields y coords rows owner result witness /\
    lh_descent_data k w exp m r cap N J G fs ps x P g (\i. lh_sub s (W i)) B tag count /\
    lh_paint_frame k w r N ps x ps x h /\ n < LENGTH zs /\ EL n zs = lh_assume f /\
    lh_painted P g n f marked /\
    lh_follow k (lh_notes k w r N J G (lh_before_field x fields n)
                 (ITER n (lh_push {}) h) marked) inputs cs tag is
    ==> ?i. B = lh_sub s (W i) /\ i < LENGTH fs /\
          (i,is) IN lh_prior_inputs (lh_truth_rules k (lh_eval k y r) x coords rows owner result) witness`;
  lh_check "LH_OBSERVED_ORIGIN" LH_OBSERVED_ORIGIN
    `!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits nr names B n t g N J G K H tag count
       zs fields y coords rows owner result witness inputs cs is.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps in
    let D = lh_scan_domain e old (ls,l) q hits m (lh_vocab sigs) r0 in
    let U = lh_scanned_term e old (ls,l) q in
    let W = \i. lh_sub s (lh_inst rho (lh_catalogue_call vs i)) in
    let target = lh_after_scan now later params ren s rho n t in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < l /\
    lh_scan_observers k w v r0 r N J G K H x d s rho B g tag count
      e old (ls,l) q hits now later params ren visits m (lh_vocab sigs) names /\
    D n t /\ lh_visits_in now later params ren visits n (lh_special_term s rho n t) /\
    (!i. i < l ==> x i = lh_eval k v r d (s i) /\ lh_pure (lh_notes k v r N K H d (\j. {}) (s i))) /\
    lh_indexed e /\ lh_earlier_observer k w e m r0 cap N J G wide ps x g /\
    (!i. i < LENGTH wide /\ W i = B ==> count = LENGTH (lh_indices (EL i wide))) /\
    lh_return_row k w e m r0 cap wide ps x zs fields y coords rows owner result witness /\
    n < LENGTH zs /\ EL n zs = lh_assume (U n t) /\
    lh_follow k (lh_notes k v r N K H (lh_before_field d fields n) (\j. {}) target)
      inputs cs tag is
    ==> ?i. B = W i /\ i < LENGTH wide /\
         (i,is) IN lh_prior_inputs (lh_truth_rules k (lh_eval k y r0) x coords rows owner result) witness`;
  lh_check "LH_EXPANDED_FIELDS_CTX" LH_EXPANDED_FIELDS_CTX
    `!e m r cap wide ps h vs z.
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let c = EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide)) in
    lh_check_families e m r cap wide ps h /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ z IN lh_row_range vs
    ==> ?qs. lh_derives exp m r cap (lh_ctx (APPEND qs (lh_fields c)))`;
  lh_check "LH_RETURN_WALK" LH_RETURN_WALK
    `!k:num->A->bool e m r cap wide ps h vs z u w x fields p.
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let c = EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide)) in
    lh_check_families e m r cap wide ps h /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ z IN lh_row_range vs /\
    lh_prepared exp /\ lh_agrees (lh_vocab exp) u w /\
    lh_written_at k u r x wide vs p z fields
    ==> ?endd. lh_walk_fields k w r x (lh_fields c) fields endd`;
  lh_check "LH_INSTALLED_RETURN" LH_INSTALLED_RETURN
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out u x fields y
       xs witness l p.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let z = lh_row_number k witness in
    let c = EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let cs = lh_row_range vs and owner = lh_row_index vs and ev = lh_eval k y r in
    let prev = lh_truth_rules k ev x cs rows owner result in
    let C = lh_written_at k u r x wide vs in
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_prepared e /\ lh_agrees (lh_vocab e) w y /\
    lh_prepared exp /\ lh_agrees (lh_vocab exp) u w /\
    lh_walk_fields k y r (\j. lh_star k) ps xs x /\
    lh_applicable prev witness /\ z IN cs /\ C p z fields /\
    lh_match_given k (rows z) (SND (lh_unpair k witness)) fields /\
    lh_field_tuple k (rows z) fields = SND (lh_unpair k witness) /\
    0 < l /\ (!j. j IN cs ==> lh_layout k ev l x (rows j)) /\
    lh_predicate_presentation k ev x cs rows owner result (lh_generated prev) C
    ==> lh_return_row k w e m r cap wide ps x (lh_fields c) fields y cs rows owner result witness`;
  lh_check "LH_HISTORY_TWINS" LH_HISTORY_TWINS
    `!l0 limit0 l limit e0 us r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 q0 roots0 bundles0
     e m r cap fs ks hits wide vs packs out q roots bundles qs i z b z' j.
    let ps = lh_pars (HD fs) and ps0 = lh_pars (HD fs0) in
    let p = (lh_formals m,LENGTH ps) and p0 = (lh_formals (LENGTH us),LENGTH ps0) in
    let s = MAP lh_name fs and s0 = MAP lh_name fs0 in
    let a = lh_row_ctor vs z' and a0 = lh_row_ctor vs0 z in
    let c = EL j (lh_ctors (EL b wide)) and c0 = EL j (lh_ctors (EL i wide0)) in
    let sigs0 = APPEND e0 (lh_permit r0 (lh_headers (LENGTH us) fs0)) in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_program lh_catalog limit0 [] l0 /\ e0 = lh_record_run [] l0 /\ lh_prepared sigs0 /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\ lh_prepared sigs /\
    lh_install e0 (LENGTH us) r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 /\
    lh_renaming e0 (LENGTH us) fs0 ps0 ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_row_at vs0 i z j /\ lh_row_at vs b z' j /\ a = lh_special_ctor ps us qs a0
    ==> lh_twin_fields e0 s0 p0 q0 hits0 (LENGTH us) (lh_vocab sigs0) r0
          e s p q hits (lh_feed lh_var qs) (lh_actuals us)
          (lh_fields c0) (lh_fields c)`;
  lh_check "LH_TWIN_ORIGIN" LH_TWIN_ORIGIN
    `!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits nr names B n f g N J G K H tag count
       zs fields y coords rows owner result witness inputs cs is ds.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps in
    let W = \i. lh_sub s (lh_inst rho (lh_catalogue_call vs i)) in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < l /\
    lh_scan_observers k w v r0 r N J G K H x d s rho B g tag count
      e old (ls,l) q hits now later params ren visits m (lh_vocab sigs) names /\
    (!i. i < l ==> x i = lh_eval k v r d (s i) /\ lh_pure (lh_notes k v r N K H d (\j. {}) (s i))) /\
    lh_indexed e /\ lh_earlier_observer k w e m r0 cap N J G wide ps x g /\
    (!i. i < LENGTH wide /\ W i = B ==> count = LENGTH (lh_indices (EL i wide))) /\
    lh_return_row k w e m r0 cap wide ps x zs fields y coords rows owner result witness /\
    lh_twin_fields e old (ls,l) q hits m (lh_vocab sigs) r0 now later params ren visits s rho zs ds /\
    n < LENGTH ds /\ EL n ds = lh_assume f /\
    lh_follow k (lh_notes k v r N K H (lh_before_field d fields n) (\j. {}) f)
      inputs cs tag is
    ==> ?i. B = W i /\ i < LENGTH wide /\
         (i,is) IN lh_prior_inputs (lh_truth_rules k (lh_eval k y r0) x coords rows owner result) witness`;
  lh_check "LH_HISTORY_ORIGIN" LH_HISTORY_ORIGIN
    `!k:num->A->bool w x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       nr names g N J G K H label zs fields y coords rows owner result witness
       a m1 cap1 fs1 ks1 hits1 wide1 vs1 packs1 out1 q1 roots1 bundles1 args z p shape
       n u b es ts sample.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and ps1 = lh_pars (HD fs1) and h1 = lh_height (HD fs1) in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let exp1 = APPEND now (lh_permit r (lh_headers m1 wide1)) in
    let v = lh_comparison_table k a now m1 r cap1 fs1 wide1 ps1 h1 vs1 ks1 q1 in
    let pick = lh_pick_row now exp1 m1 r cap1 wide1 ps1 h1 vs1 in
    let slots = FST (lh_at_row vs1 pick z) and ev = lh_eval k a r in
    let ds = lh_fields (EL (lh_row_tag vs1 z) (lh_ctors (EL (lh_row_index vs1 z) wide1))) in
    let B = lh_catalogue_prefix now wide1 vs1 b in
    let old = lh_truth_rules k (lh_eval k y r0) x coords rows owner result in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\ lh_indexed e /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < LENGTH ps /\
    oc_sizes k /\ lh_live k now a /\ lh_indexed now /\
    lh_install now m1 r cap1 fs1 ks1 hits1 wide1 vs1 packs1 out1 /\
    lh_renaming now m1 fs1 ps1 ks1 hits1 wide1 q1 roots1 bundles1 /\
    lh_walk_fields k a r (\j. lh_star k) ps1 args d /\ z IN lh_row_range vs1 /\
    lh_written_at k v r d wide1 vs1 p z fields /\ lh_match_given k slots shape fields /\
    shape IN lh_choices k ev d slots /\ lh_branch_at k d slots shape n u b es ts /\
    sample IN lh_samples k ev u es /\
    lh_twin_fields e (MAP lh_name fs) (lh_formals m,LENGTH ps) q hits m (lh_vocab sigs) r0
        now (MAP lh_name fs1) (lh_formals m1,LENGTH ps1) q1 hits1 s rho zs ds /\
    (~lh_from_args names s B ==>
       lh_return_row k w e m r0 cap wide ps x zs fields y coords rows owner result witness /\
       lh_origin_tables k w v x r d s rho e m r0 cap fs hits wide vs q
         now m1 cap1 fs1 hits1 wide1 vs1 q1 names b g N J G K H label)
    ==> lh_child_origin names s (\i. lh_inst rho (lh_catalogue_call vs i))
          (lh_prior_inputs old witness) B (MAP (ev (lh_extend_tuple k u sample)) ts)`;;
