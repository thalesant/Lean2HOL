(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_ROOT_OPERATIONS; LH_COPIED_CALL_EQUATION; LH_COPIED_CALL;
     LH_ROOT_EXACT; LH_ORIGINAL_CALL; LH_WRITTEN_RESULT;
     LH_WRITTEN_CALL; LH_CONSTRUCTOR_OUTPUT; LH_SELECTED_OUTPUT] in
  if List.length results <> 9 || List.length (List.sort_uniq compare results) <> 9
  then failwith "stage 14 constructor_output inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 constructor_output result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_COPIED_CALL_EQUATION" LH_COPIED_CALL_EQUATION
    `!k:num->A->bool w u y l limit sigs m r cap ps h gs us args f j d.
    let e = lh_record_run [] l in
    let E = lh_eval k u r d and a = EL j (lh_ctors f) in
    lh_program lh_catalog limit [] l /\ lh_indexed e /\ lh_live k e w /\
    lh_ctor_data k w e /\ lh_same_keys e sigs /\ lh_vocab e SUBSET lh_vocab sigs /\
    lh_agrees (lh_vocab e) w u /\ lh_agrees (lh_vocab sigs) u y /\
    lh_live k sigs u /\ lh_fits k u r ps d /\
    lh_copy_guards e sigs m r cap ps h (lh_nested gs us args) /\
    MEM f gs /\ j < LENGTH (lh_ctors f)
    ==> !ix ys. SND (lh_ctor_meaning k u (lh_leval r o lh_actuals us)
                   (E o lh_feed lh_var args) a) ix ys ==>
        let t = lh_run_args k (E (lh_call (lh_name f) us args)) ix in
        lh_run_args k (lh_eval k y r d (lh_call (lh_cname a) us args)) ys =
          lh_make k (lh_leval r h) t j ys`;
  lh_check "LH_COPIED_CALL" LH_COPIED_CALL
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i j y l limit.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let a = EL i vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\
    i < LENGTH wide /\ LENGTH fs <= i /\
    j < LENGTH (lh_ctors (EL i wide)) /\ j < LENGTH (lh_ctors (lh_owner a))
    ==> !ix ys. SND (lh_ctor_meaning k u r d (EL j (lh_ctors (EL i wide)))) ix ys ==>
        lh_run_args k (lh_eval k y r d
            (lh_call (lh_cname (EL j (lh_ctors (lh_owner a)))) (lh_levels a) (lh_fixed_args a))) ys =
        lh_make k (lh_leval r h) (lh_public_code k u r d vs (i,ix)) j ys`;
  lh_check "LH_ROOT_EXACT" LH_ROOT_EXACT
    `!k:num->A->bool w v y u e m r cap fs ps h f j xs d ix ys.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let a = EL j (lh_ctors f) and ns = list_of_seq r m in
    let t = lh_run_args k (u (lh_global (lh_name f) ns) []) (APPEND xs ix) in
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w v /\
    lh_live k sigs v /\ lh_agrees (lh_vocab sigs) v y /\ lh_agrees (lh_vocab sigs) v u /\
    lh_check_families e m r cap fs ps h /\ MEM f fs /\ j < LENGTH (lh_ctors f) /\
    lh_owner_laws k w v m r ps h f /\
    y (lh_global (lh_cname a) ns) [] = lh_constructor k v m r h f j a /\
    lh_walk_fields k w r (\i. lh_star k) ps xs d /\
    SND (lh_ctor_meaning k v r d a) ix ys
    ==> lh_run_args k (y (lh_global (lh_cname a) ns) []) (APPEND xs ys) =
          lh_make k (lh_leval r h) t j ys`;
  lh_check "LH_ORIGINAL_CALL" LH_ORIGINAL_CALL
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i j y.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let a = EL i vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\ lh_root_operations k w v y m r fs ps h /\
    i < LENGTH fs /\ j < LENGTH (lh_ctors (EL i wide)) /\ j < LENGTH (lh_ctors (lh_owner a))
    ==> !ix ys. SND (lh_ctor_meaning k u r d (EL j (lh_ctors (EL i wide)))) ix ys ==>
        lh_run_args k (lh_eval k y r d
            (lh_call (lh_cname (EL j (lh_ctors (lh_owner a)))) (lh_levels a) (lh_fixed_args a))) ys =
        lh_make k (lh_leval r h) (lh_public_code k u r d vs (i,ix)) j ys`;
  lh_check "LH_WRITTEN_RESULT" LH_WRITTEN_RESULT
    `!k:num->A->bool u r d wide vs z q ys.
    let i = lh_row_index vs z and j = lh_row_tag vs z in
    let a = EL i vs in
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ ALL lh_source_view vs /\
    z IN lh_row_range vs /\ lh_written_at k u r d wide vs q z ys
    ==> i < LENGTH wide /\ j < LENGTH (lh_ctors (EL i wide)) /\
        j < LENGTH (lh_ctors (lh_owner a)) /\
        lh_cname (lh_row_ctor vs z) = lh_cname (EL j (lh_ctors (lh_owner a))) /\
        FST q = i /\
        SND (lh_ctor_meaning k u r d (EL j (lh_ctors (EL i wide)))) (SND q) ys`;
  lh_check "LH_WRITTEN_CALL" LH_WRITTEN_CALL
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y l limit.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\ lh_root_operations k w v y m r fs ps h
    ==> !z p ys. z IN lh_row_range vs /\ lh_written_at k u r d wide vs p z ys ==>
        let a = EL (lh_row_index vs z) vs in
        lh_run_args k (lh_eval k y r d
            (lh_call (lh_cname (lh_row_ctor vs z)) (lh_levels a) (lh_fixed_args a))) ys =
        lh_make k (lh_leval r h) (lh_public_code k u r d vs p) (lh_row_tag vs z) ys`;
  lh_check "LH_CONSTRUCTOR_OUTPUT" LH_CONSTRUCTOR_OUTPUT
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y l limit.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    lh_root_operations k w v y m r fs ps h /\
    (!z. D z ==> c z = public z)
    ==> !s f. lh_applicable sys (s,f) ==>
          let z = lh_shape_index k ev d (lh_row_index vs) result s in
          let j = lh_row_number k s and ys = lh_stored k ev d rows s f F in
          let view = EL (lh_row_index vs j) vs in
          let a = lh_run_args k (lh_eval k y r d
            (lh_call (lh_cname (lh_row_ctor vs j)) (lh_levels view) (lh_fixed_args view))) ys in
          a = lh_make k (lh_leval r h) (public z) (lh_row_tag vs j) ys /\
          D z /\ j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys /\
          lh_out sys (s,f) = (z,a) /\ a IN lh_el k (public z)`;
  lh_check "LH_SELECTED_OUTPUT" LH_SELECTED_OUTPUT
    `!k:num->A->bool raw next w e a m fs ks hits wide vs packs q roots bundles xs d s l limit.
    let r = lh_select_levels e a (list_of_seq s m) and cap = lh_select_cap e a in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_backs e a s /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    (!g. MEM g fs ==> lh_owner_laws k w v m r ps h g) /\
    (!z. D z ==> c z = public z)
    ==> !shape f. lh_applicable sys (shape,f) ==>
          let z = lh_shape_index k ev d (lh_row_index vs) result shape in
          let j = lh_row_number k shape and ys = lh_stored k ev d rows shape f F in
          let view = EL (lh_row_index vs j) vs in
          let a = lh_run_args k (lh_eval k y r d
            (lh_call (lh_cname (lh_row_ctor vs j)) (lh_levels view) (lh_fixed_args view))) ys in
          a = lh_make k (lh_leval r h) (public z) (lh_row_tag vs j) ys /\
          D z /\ j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys /\
          lh_out sys (shape,f) = (z,a) /\ a IN lh_el k (public z)`;;
