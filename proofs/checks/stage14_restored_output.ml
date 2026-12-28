(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_COMPILED_NODE; LH_DIRECT_MAKE; LH_DESCRIPTOR_CONNECTED;
     LH_CONNECTED_BOUNDARY; LH_RESTORED_CONNECTED; LH_RESTORED_REPACK;
     LH_WRITTEN_APPLICABLE; LH_RESTORED_APPLICABLE; LH_RESTORED_OUTPUT] in
  if List.length results <> 9 || List.length (List.sort_uniq compare results) <> 9
  then failwith "stage 14 restored_output inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 restored_output result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_DIRECT_MAKE" LH_DIRECT_MAKE
    `!k:num->A->bool h v d b tab cs rows owner result tag desc s f.
    let q = lh_shape_index k v d owner result s in
    lh_direct_ready k h v d b tab cs rows /\ desc q IN lh_stage k h
    ==> lh_make k h (lh_direct_header k h v d b tab cs rows owner result tag desc q)
          (tag (lh_row_number k s)) (lh_stored k v d rows s f F) =
        lh_direct_node k h v d b tab rows owner result tag s f`;
  lh_check "LH_DESCRIPTOR_CONNECTED" LH_DESCRIPTOR_CONNECTED
    `!k:num->A->bool w v e m r cap wide ps h vs d.
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs
    ==> lh_connected k ev d (lh_row_range vs) rows (lh_row_index vs) result node c /\
        (!q. c q IN lh_class k (lh_leval r h) /\ lh_el k (c q) = lh_fiber sys q) /\
        (0 < lh_leval r h ==> lh_distinguishes k ev d rows sys) /\
        (!s f. lh_make k (lh_leval r h) (c (lh_shape_index k ev d (lh_row_index vs) result s))
            (lh_row_tag vs (lh_row_number k s)) (lh_stored k ev d rows s f F) = node s f)`;
  lh_check "LH_CONNECTED_BOUNDARY" LH_CONNECTED_BOUNDARY
    `!k:num->A->bool ev d cs rows owner result tag node c public D h.
    let sys = lh_compact_rules k ev d cs rows owner result node in
    (!q. lh_el k (c q) = lh_fiber sys q) /\
    (!q. D q ==> c q = public q) /\
    (!s. s IN lh_shape_set k ev d cs rows ==>
       D (lh_shape_index k ev d owner result s) /\
       !x. x IN lh_shape_ports k ev d rows s ==> D (lh_shape_target k ev d rows s x)) /\
    (!s f. lh_make k h (c (lh_shape_index k ev d owner result s))
         (tag (lh_row_number k s)) (lh_stored k ev d rows s f F) = node s f)
    ==> !s. s IN lh_shape_set k ev d cs rows ==>
       let q = lh_shape_index k ev d owner result s in
       D q /\ c q = public q /\ lh_el k (public q) = lh_fiber sys q /\
       (!f. lh_make k h (public q) (tag (lh_row_number k s)) (lh_stored k ev d rows s f F) =
            node s f) /\
       (!x. x IN lh_shape_ports k ev d rows s ==>
           let z = lh_shape_target k ev d rows s x in
           D z /\ c z = public z /\ lh_el k (public z) = lh_fiber sys z)`;
  lh_check "LH_RESTORED_CONNECTED" LH_RESTORED_CONNECTED
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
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
    (!z. D z ==> c z = public z)
    ==> lh_loaded_code k u r m wide xs d c = c /\
        lh_completes k u r m wide ps d c /\
        lh_connected k ev d (lh_row_range vs) rows (lh_row_index vs) result node c /\
        (!z. c z IN lh_class k (lh_leval r h) /\ lh_el k (c z) = lh_fiber sys z) /\
        (0 < lh_leval r h ==> lh_distinguishes k ev d rows sys) /\
        (!s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
          let z = lh_shape_index k ev d (lh_row_index vs) result s in
          D z /\ c z = public z /\ lh_el k (public z) = lh_fiber sys z /\
          (!f. lh_make k (lh_leval r h) (public z) (lh_row_tag vs (lh_row_number k s))
               (lh_stored k ev d rows s f F) = node s f) /\
          (!x. x IN lh_shape_ports k ev d rows s ==>
             let p = lh_shape_target k ev d rows s x in
             D p /\ c p = public p /\ lh_el k (public p) = lh_fiber sys p))`;
  lh_check "LH_RESTORED_REPACK" LH_RESTORED_REPACK
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z)
    ==> !j. j IN lh_row_range vs ==>
        let slots = rows j and ts = result j in
        (!q ys. lh_written_at k u r d wide vs q j ys ==>
           lh_field_tuple k slots ys IN lh_choices k ev d slots /\
           lh_match_given k slots (lh_field_tuple k slots ys) ys /\
           q = lh_index_at ev (lh_extend_tuple k d (lh_field_tuple k slots ys)) (lh_row_index vs j) ts) /\
        (!x ys. x IN lh_choices k ev d slots ==>
          (lh_actual_fields k ev d slots 0 x (c o lh_port_target k ev d slots 0 x) ys <=>
           lh_match_given k slots x ys /\
           lh_written_at k u r d wide vs
              (lh_index_at ev (lh_extend_tuple k d x) (lh_row_index vs j) ts) j ys))`;
  lh_check "LH_WRITTEN_APPLICABLE" LH_WRITTEN_APPLICABLE
    `!k:num->A->bool v d cs rows owner result node code written h.
    let sys = lh_compact_rules k v d cs rows owner result node in
    oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
    lh_connected k v d cs rows owner result node code /\
    (!j. j IN cs ==>
      (!q ys. written q j ys ==>
          lh_field_tuple k (rows j) ys IN lh_choices k v d (rows j) /\
          lh_match_given k (rows j) (lh_field_tuple k (rows j) ys) ys /\
          q = lh_index_at v (lh_extend_tuple k d (lh_field_tuple k (rows j) ys))
                (owner j) (result j)) /\
      (!x ys. x IN lh_choices k v d (rows j) ==>
          (lh_actual_fields k v d (rows j) 0 x (code o lh_port_target k v d (rows j) 0 x) ys <=>
           lh_match_given k (rows j) x ys /\
           written (lh_index_at v (lh_extend_tuple k d x) (owner j) (result j)) j ys)))
    ==> !q j ys. j IN cs /\ written q j ys <=>
        ?s f. lh_applicable sys (s,f) /\ lh_row_number k s = j /\
              lh_shape_index k v d owner result s = q /\ lh_stored k v d rows s f F = ys`;
  lh_check "LH_RESTORED_APPLICABLE" LH_RESTORED_APPLICABLE
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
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
    (!z. D z ==> c z = public z)
    ==> !z j ys. j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys <=>
        ?s f. lh_applicable sys (s,f) /\ lh_row_number k s = j /\
              lh_shape_index k ev d (lh_row_index vs) result s = z /\
              lh_stored k ev d rows s f F = ys`;
  lh_check "LH_RESTORED_OUTPUT" LH_RESTORED_OUTPUT
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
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
    (!z. D z ==> c z = public z)
    ==> !s f. lh_applicable sys (s,f) ==>
          let z = lh_shape_index k ev d (lh_row_index vs) result s in
          let j = lh_row_number k s and ys = lh_stored k ev d rows s f F in
          let a = lh_make k (lh_leval r h) (public z) (lh_row_tag vs j) ys in
          D z /\ j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys /\
          lh_out sys (s,f) = (z,a) /\ a IN lh_el k (public z)`;;
