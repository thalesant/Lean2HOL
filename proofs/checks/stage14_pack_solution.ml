(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_RULE_ELIM; LH_RULE_MOTIVES; LH_PACK_METHOD_AT;
     LH_PACK_METHODS; LH_ONLY_ROW; LH_SINGLE_WRITTEN;
     LH_LARGE_RECOVER; LH_COMPARISON_PACK; LH_PACK_DISTINGUISHES;
     LH_GENERATED_MOTIVES; LH_PACK_SOLUTION] in
  if List.length results <> 11 || List.length (List.sort_uniq compare results) <> 11
  then failwith "stage 14 pack_solution inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 pack_solution result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_RULE_ELIM" LH_RULE_ELIM
    `!k:num->A->bool y rho d vs z p is level j ev rows R target ok v.
    let es = lh_fields (lh_row_ctor vs z) and ss = lh_row_shapes vs z in
    let ts = lh_children ss in
    let hyp = \l. lh_ih (LENGTH p) (LENGTH ss + l) (EL l ts) (EL (EL l ts) ss) in
    let t = lh_method_result vs z (LENGTH p) (LENGTH ts) in
    oc_sizes k /\ LENGTH p = LENGTH vs + z /\ lh_class_path k y rho d es is /\
    v IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_method vs z)) /\
    (!ys. lh_walk_fields k y rho d es ys (lh_row_values d ys) ==>
          ?s f. R s f /\ lh_stored k ev d rows s f F = ys) /\
    (!s f. R s f ==>
      let ys = lh_stored k ev d rows s f F in
      let q = lh_row_values d (APPEND p ys) in
      lh_walk_fields k y rho d es ys (lh_row_values d ys) /\
      target s f IN lh_class k j /\
      (!ih. LENGTH ih = LENGTH ts ==> lh_eval k y rho (lh_row_values q ih) t = target s f) /\
      (!l ih. l < LENGTH ts /\ LENGTH ih = l ==>
            lh_eval k y rho (lh_row_values q ih) (hyp l) IN lh_class k (level l)) /\
      (!a. ok s f a ==>
          let hs = lh_stored k ev d rows s a T in
          LENGTH hs = LENGTH ts /\
          lh_walk_fields k y rho q (list_of_seq (\l. lh_assume (hyp l)) (LENGTH ts))
            hs (lh_row_values q hs)))
    ==> !s f a. R s f /\ ok s f a ==>
        lh_run_args k v (APPEND (lh_stored k ev d rows s f F)
          (lh_stored k ev d rows s a T)) IN lh_el k (target s f)`;
  lh_check "LH_RULE_MOTIVES" LH_RULE_MOTIVES
    `!k:num->A->bool ev d vs rows result node D j ls p.
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    (!q. D q ==> FST q < LENGTH vs /\
       !x. x IN lh_fiber sys q ==> lh_motive_code k ls q x IN lh_class k j) /\
    (!s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
       D (lh_shape_index k ev d (lh_row_index vs) result s) /\
       (!b. b IN lh_shape_ports k ev d rows s ==> D (lh_shape_target k ev d rows s b))) /\
    (!i. i < LENGTH vs ==> EL i p = EL i ls)
    ==> !s f. lh_applicable sys (s,f) ==>
      let z = lh_shape_index k ev d (lh_row_index vs) result s in
      let t = lh_shape_target k ev d rows s in
      lh_motive_code k ls z (node s f) IN lh_class k j /\
      lh_motive_code k p z (node s f) = lh_motive_code k ls z (node s f) /\
      (!b. b IN lh_shape_ports k ev d rows s ==>
        lh_motive_code k p (t b) (f b) IN lh_class k j /\
        lh_motive_code k p (t b) (f b) = lh_motive_code k ls (t b) (f b))`;
  lh_check "LH_PACK_METHOD_AT" LH_PACK_METHOD_AT
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho l limit j ls.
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
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m
    /\ (!z. D z ==> lh_el k (public z) = lh_fiber sys z /\
              !x. x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k j) /\
    (!s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
       D (lh_shape_index k ev d (lh_row_index vs) result s) /\
       (!b. b IN lh_shape_ports k ev d rows s ==> D (lh_shape_target k ev d rows s b)))
    ==> !z p. z IN lh_row_range vs /\ LENGTH p = LENGTH vs + z /\
        (!i. i < LENGTH vs ==> EL i p = EL i ls) /\
        EL (LENGTH vs + z) ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_method vs z))
        ==> !s f a. (lh_applicable sys (s,f) /\ lh_row_number k s = z) /\
            (!x. x IN lh_shape_ports k ev d rows s ==>
              a x IN lh_el k (lh_motive_code k ls (lh_shape_target k ev d rows s x) (f x)))
            ==> lh_run_args k (EL (LENGTH vs + z) ls)
                  (APPEND (lh_stored k ev d rows s f F) (lh_stored k ev d rows s a T)) IN
                lh_el k (lh_motive_code k ls (lh_shape_index k ev d (lh_row_index vs) result s)
                  (node s f))`;
  lh_check "LH_PACK_METHODS" LH_PACK_METHODS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho l limit j ls.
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
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m
    /\ (!z. D z ==> lh_el k (public z) = lh_fiber sys z /\
              !x. x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k j) /\
    (!s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
       D (lh_shape_index k ev d (lh_row_index vs) result s) /\
       (!b. b IN lh_shape_ports k ev d rows s ==> D (lh_shape_target k ev d rows s b))) /\
    (!z. z < LENGTH (lh_rows vs) ==>
       ?p. LENGTH p = LENGTH vs + z /\
           (!i. i < LENGTH vs + z ==> EL i p = EL i ls) /\
           EL (LENGTH vs + z) ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_method vs z)))
    ==> lh_methods sys (\w. lh_el k (lh_motive_code k ls (FST w) (SND w)))
          (lh_run_method k ev d rows (\z. EL (LENGTH vs + z) ls))`;
  lh_check "LH_ONLY_ROW" LH_ONLY_ROW
    `!f vs z.
    MAP lh_outline [f] = MAP (lh_outline o lh_spec) vs /\
    LENGTH (lh_ctors f) <= 1 /\ z IN lh_row_range vs
    ==> lh_row_index vs z = 0 /\ lh_row_tag vs z = 0 /\ LENGTH (lh_ctors f) = 1`;
  lh_check "LH_SINGLE_WRITTEN" LH_SINGLE_WRITTEN
    `!k:num->A->bool u e m r rho cap h f vs d p z ys.
    let ps = lh_pars f and a = HD (lh_ctors f) in
    let exp = APPEND e (lh_permit rho (lh_headers m [f])) in
    lh_check_families e m r cap [f] ps h /\
    MAP lh_outline [f] = MAP (lh_outline o lh_spec) vs /\
    list_of_seq rho m = list_of_seq r m /\ lh_leval r h = 0 /\
    lh_large_elim exp m rho cap [f] h /\
    z IN lh_row_range vs /\ lh_written_at k u r d [f] vs p z ys
    ==> lh_row_at vs 0 z 0 /\
        lh_singleton_fields exp m rho cap ps (lh_results a) (lh_fields a) /\
        SND (lh_ctor_meaning k u rho d a) (SND p) ys`;
  lh_check "LH_LARGE_RECOVER" LH_LARGE_RECOVER
    `!k:num->A->bool u e m r rho cap h wide vs d p z ys t xs.
    let ps = lh_pars (HD wide) and exp = APPEND e (lh_permit rho (lh_headers m wide)) in
    oc_sizes k /\ lh_check_families e m r cap wide ps h /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\
    list_of_seq rho m = list_of_seq r m /\ lh_leval r h = 0 /\
    lh_large_elim exp m rho cap wide h /\
    lh_realization k u exp m rho cap /\ lh_fits k u rho ps d /\
    z IN lh_row_range vs /\ lh_written_at k u r d wide vs p z ys /\
    t IN lh_row_range vs /\ lh_written_at k u r d wide vs p t xs
    ==> z = t /\ ys = xs`;
  lh_check "LH_COMPARISON_PACK" LH_COMPARISON_PACK
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d rho.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit rho (lh_headers m wide)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    list_of_seq rho m = list_of_seq r m
    ==> ps = lh_pars (HD wide) /\ lh_realization k u exp m rho cap /\ lh_fits k u rho ps d`;
  lh_check "LH_PACK_DISTINGUISHES" LH_PACK_DISTINGUISHES
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d rho.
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
    list_of_seq rho m = list_of_seq r m /\
    lh_large_elim (APPEND e (lh_permit rho (lh_headers m wide))) m rho cap wide h
    ==> lh_distinguishes k ev d rows sys`;
  lh_check "LH_GENERATED_MOTIVES" LH_GENERATED_MOTIVES
    `!k:num->A->bool ev d vs rows result node D j ls.
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    (!z x. D z /\ x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k j) /\
    (!s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
       D (lh_shape_index k ev d (lh_row_index vs) result s))
    ==> !w. w IN lh_generated sys ==>
        D (FST w) /\ lh_motive_code k ls (FST w) (SND w) IN lh_class k j`;
  lh_check "LH_PACK_SOLUTION" LH_PACK_SOLUTION
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho l limit level ls.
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
    let j = lh_leval rho level in
    let goal = \w. lh_el k (lh_motive_code k ls (FST w) (SND w)) in
    let act = lh_run_method k ev d rows (\z. EL (LENGTH vs + z) ls) in
    lh_elim (APPEND e (lh_permit rho (lh_headers m wide))) m rho cap wide h level /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m
    /\ (!z. D z ==> lh_el k (public z) = lh_fiber sys z /\
              !x. x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k j) /\
    (!s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
       D (lh_shape_index k ev d (lh_row_index vs) result s) /\
       (!b. b IN lh_shape_ports k ev d rows s ==> D (lh_shape_target k ev d rows s b))) /\
    (!z. z < LENGTH (lh_rows vs) ==>
       ?p. LENGTH p = LENGTH vs + z /\
           (!i. i < LENGTH vs + z ==> EL i p = EL i ls) /\
           EL (LENGTH vs + z) ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_method vs z)))
    ==> lh_methods sys goal act /\ lh_compatible sys goal act /\
        lh_solves sys goal act (lh_answer sys goal act)`;;
