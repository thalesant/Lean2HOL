(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_MAJOR_CODE; LH_MOTIVE_ELIM; LH_N2_PARALLEL;
     LH_PACK_INDICES; LH_EXPAND_INDICES; LH_PACK_COPY_CALL;
     LH_PACK_COORDINATE; LH_PACK_FIBRES; LH_PACK_MOTIVES;
     LH_RESTORED_MOTIVES; LH_SELECTED_SHARED] in
  if List.length results <> 11 || List.length (List.sort_uniq compare results) <> 11
  then failwith "stage 14 selected_shared inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 selected_shared result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_MAJOR_CODE" LH_MAJOR_CODE
    `!k:num->A->bool y rho d vs i ls ix.
    let a = EL i vs in
    let u = lh_row_values (lh_row_values d ls) ix in
    let n = LENGTH ix in
    lh_eval k y rho u
       (lh_call (lh_name (lh_owner a)) (lh_levels a)
         (APPEND (MAP (lh_weaken (n+LENGTH ls)) (lh_fixed_args a)) (lh_vars n 0))) =
    lh_public_code k y rho d vs (i,ix)`;
  lh_check "LH_MOTIVE_ELIM" LH_MOTIVE_ELIM
    `!k:num->A->bool y rho d vs i v ls is h f.
    let es = lh_indices (lh_spec (EL i vs)) and public = lh_public_code k y rho d vs in
    oc_sizes k /\ i = LENGTH ls /\ lh_class_path k y rho d es is /\
    (!ix u. lh_walk_fields k y rho d es ix u ==> public (i,ix) IN lh_class k h) /\
    f IN lh_el k (lh_eval k y rho (lh_row_values d ls) (lh_motive vs v i))
    ==> !ix u x. lh_walk_fields k y rho d es ix u /\ x IN lh_el k (public (i,ix))
        ==> lh_app k (lh_run_args k f ix) x IN lh_class k (lh_leval rho v)`;
  lh_check "LH_N2_PARALLEL" LH_N2_PARALLEL
    `!es k:num->A->bool w y e m r cap g rho d u.
    lh_prepared e /\ lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders es /\ lh_n2 e m r cap g es /\ (!i. i < LENGTH g ==> d i = u i)
    ==> lh_parallel k w r d es y rho u es (\x. T) (\x. T)`;
  lh_check "LH_PACK_INDICES" LH_PACK_INDICES
    `!k:num->A->bool w y e m r cap wide ps h rho xs d i.
    let es = lh_indices (EL i wide) in
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w y /\
    list_of_seq rho m = list_of_seq r m /\ lh_check_families e m r cap wide ps h /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ i < LENGTH wide
    ==> (?is. lh_class_path k y rho d es is) /\
        (!ix. lh_index_domain k w r d wide (i,ix) <=>
              ?u. lh_walk_fields k y rho d es ix u)`;
  lh_check "LH_EXPAND_INDICES" LH_EXPAND_INDICES
    `!f e s p q names b. lh_expand_fam e s p q names f b
    ==> lh_indices f = lh_indices b`;
  lh_check "LH_PACK_COPY_CALL" LH_PACK_COPY_CALL
    `!k:num->A->bool u y sigs m r cap ps us qs f rho d.
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) u y /\
    lh_k52 sigs m r cap ps us qs f /\ list_of_seq rho m = list_of_seq r m
    ==> lh_eval k y rho d (lh_call (lh_name f) us qs) =
        lh_eval k u r d (lh_call (lh_name f) us qs)`;
  lh_check "LH_PACK_COORDINATE" LH_PACK_COORDINATE
    `!k:num->A->bool u y e m r cap fs ps h ks hits wide vs q roots bundles rho i.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) u y /\
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_fresh e (lh_names wide) /\ list_of_seq rho m = list_of_seq r m /\ i < LENGTH wide
    ==> i < LENGTH vs /\ lh_indices (lh_spec (EL i vs)) = lh_indices (EL i wide) /\
        !d ix. lh_public_code k y rho d vs (i,ix) = lh_public_code k u r d vs (i,ix)`;
  lh_check "LH_PACK_FIBRES" LH_PACK_FIBRES
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m
    ==> !i. i < LENGTH wide ==>
       let es = lh_indices (lh_spec (EL i vs)) in
       i < LENGTH vs /\ (?is. lh_class_path k y rho d es is) /\
       (!ix. lh_index_domain k w r d wide (i,ix) <=> ?z. lh_walk_fields k y rho d es ix z) /\
       (!ix. lh_index_domain k w r d wide (i,ix) ==>
           lh_public_code k y rho d vs (i,ix) = lh_public_code k u r d vs (i,ix) /\
           lh_public_code k u r d vs (i,ix) IN lh_class k (lh_leval r h))`;
  lh_check "LH_PACK_MOTIVES" LH_PACK_MOTIVES
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho ls level.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    (!i. i < LENGTH vs ==>
       ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
           EL i ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_motive vs level i)))
    ==> !z x. lh_index_domain k w r d wide z /\ x IN lh_el k (lh_public_code k u r d vs z)
              ==> lh_motive_code k ls z x IN lh_class k (lh_leval rho level)`;
  lh_check "LH_RESTORED_MOTIVES" LH_RESTORED_MOTIVES
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho ls level.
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
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    (!i. i < LENGTH vs ==>
       ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
           EL i ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_motive vs level i)))
    ==> (!z. D z ==> lh_el k (public z) = lh_fiber sys z /\
              !x. x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k (lh_leval rho level)) /\
        (!s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
             let z = lh_shape_index k ev d (lh_row_index vs) result s in
             D z /\ (!p. p IN lh_shape_ports k ev d rows s ==>
                          D (lh_shape_target k ev d rows s p)))`;
  lh_check "LH_SELECTED_SHARED" LH_SELECTED_SHARED
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows q roots bundles i.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    let sh = lh_shared ps vs l and p = lh_derives out n r cap in
    let maj = lh_major_tel (EL i vs) (lh_width vs) and pair = EL i tys in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    MEM (lh_peers n l peers tys rows) packs /\
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f) /\
    i < LENGTH vs /\ lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w b (\j. lh_star k) ps xs d /\ lh_index_domain k w b d wide z ==>
       lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z)
    ==> ?ds ts. FST pair = APPEND ds ts /\ lh_align r cap p [] sh ds /\
      lh_align r cap p sh maj ts /\ LENGTH ds = LENGTH sh /\
      !u. lh_fits k y r ds u ==>
      let args = REVERSE (list_of_seq u (LENGTH ds)) and start = \j. lh_star k in
      ?xs ls d. args = APPEND xs ls /\ LENGTH xs = LENGTH ps /\
        lh_walk_fields k w b start ps xs d /\ d = lh_row_values start xs /\
        lh_fits k y r sh (lh_row_values d ls) /\
        (!j. j < LENGTH sh ==> lh_row_values d ls j = u j) /\ LENGTH ls = lh_width vs /\
        (!i. i < LENGTH vs ==>
           ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
               EL i ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_motive vs l i))) /\
        (!j. j < LENGTH (lh_rows vs) ==>
           ?p. LENGTH p = LENGTH vs + j /\
               (!h. h < LENGTH vs + j ==> EL h p = EL h ls) /\
               EL (LENGTH vs + j) ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_method vs j))) /\
        let exp = APPEND e (lh_permit b (lh_headers m wide)) in
        let pick = lh_pick_row e exp m b cap wide ps h vs and ev = lh_eval k w b in
        let fields = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
        let node = lh_compiled_node k w e m b cap wide ps h vs d in
        let sys = lh_compact_rules k ev d (lh_row_range vs) fields (lh_row_index vs) result node in
        let D = lh_index_domain k w b d wide and public = lh_public_code k tab b d vs in
        (!z. D z ==> lh_el k (public z) = lh_fiber sys z /\
              !x. x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k (lh_leval r l)) /\
        (!s. s IN lh_shape_set k ev d (lh_row_range vs) fields ==>
             let z = lh_shape_index k ev d (lh_row_index vs) result s in
             D z /\ (!p. p IN lh_shape_ports k ev d fields s ==>
                          D (lh_shape_target k ev d fields s p)))`;;
