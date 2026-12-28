(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PACK_ROW_DATA; LH_WRITTEN_IFF; LH_CTOR_PATH;
     LH_KEPT_FIELD_PATH; LH_SPECIAL_FIELD_PATH; LH_COPY_FIELD_PATH;
     LH_PACK_FIELD_PATH; LH_PACK_FIELDS; LH_PACK_RECOVER] in
  if List.length results <> 9 || List.length (List.sort_uniq compare results) <> 9
  then failwith "stage 14 pack_recover inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 pack_recover result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PACK_ROW_DATA" LH_PACK_ROW_DATA
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y l limit rho.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\ list_of_seq rho m = list_of_seq r m
    ==> !z. z IN lh_row_range vs ==>
        let a = EL (lh_row_index vs z) vs in
        lh_row_index vs z < LENGTH wide /\ lh_row_tag vs z < LENGTH (lh_ctors (lh_owner a)) /\
        MAP (lh_leval rho) (lh_levels a) = MAP (lh_leval r) (lh_levels a) /\
        MAP (lh_eval k y rho d) (lh_fixed_args a) = MAP (lh_eval k y r d) (lh_fixed_args a) /\
        lh_ctor_meaning k y rho d (lh_row_ctor vs z) =
        lh_ctor_meaning k u r d (EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide)))`;
  lh_check "LH_WRITTEN_IFF" LH_WRITTEN_IFF
    `!k:num->A->bool u r d wide vs z p ys.
    let i = lh_row_index vs z and j = lh_row_tag vs z in
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ z IN lh_row_range vs
    ==> (lh_written_at k u r d wide vs p z ys <=>
         FST p = i /\ SND (lh_ctor_meaning k u r d (EL j (lh_ctors (EL i wide)))) (SND p) ys)`;
  lh_check "LH_CTOR_PATH" LH_CTOR_PATH
    `!a k:num->A->bool v y e m b cap fs ps h f xs d rho u.
    let env = APPEND e (lh_permit b (lh_headers m fs)) in
    oc_sizes k /\ lh_live k env v /\ lh_agrees (lh_vocab env) v y /\
    lh_check_families e m b cap fs ps h /\ MEM f fs /\ MEM a (lh_ctors f) /\
    lh_walk_fields k v b (\j. lh_star k) ps xs d /\ list_of_seq rho m = list_of_seq b m /\
    (!i. i < LENGTH (lh_pars f) ==> d i = u i)
    ==> lh_binders (lh_fields a) /\ ?is. lh_class_path k y rho u (lh_fields a) is`;
  lh_check "LH_KEPT_FIELD_PATH" LH_KEPT_FIELD_PATH
    `!k:num->A->bool y sigs n r bound g d f j us args t rho.
    ~MEM lh_templates sigs /\ lh_keeps_ctor k y sigs f j /\
    lh_decl sigs n r bound (lh_cname (EL j (lh_ctors f))) us t /\
    lh_k52 sigs n r bound g us args f /\
    lh_realization k y sigs n r bound /\ lh_fits k y r g d /\
    lh_prepared sigs /\ list_of_seq rho n = list_of_seq r n
    ==> ?is. lh_class_path k y rho d
      (lh_fields (lh_special_ctor g us args (EL j (lh_ctors f)))) is`;
  lh_check "LH_SPECIAL_FIELD_PATH" LH_SPECIAL_FIELD_PATH
    `!k:num->A->bool y l cap sigs m r bound ps h fs us qs f j d rho.
    lh_program lh_catalog cap [] l /\
    lh_same_keys (lh_record_run [] l) sigs /\ ~MEM lh_templates sigs /\
    lh_copy_guards (lh_record_run [] l) sigs m r bound ps h (lh_nested fs us qs) /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\
    lh_keeps_ctor k y sigs f j /\ lh_realization k y sigs m r bound /\
    lh_fits k y r ps d /\ lh_prepared sigs /\ list_of_seq rho m = list_of_seq r m
    ==> ?is. lh_class_path k y rho d
        (lh_fields (lh_special_ctor ps us qs (EL j (lh_ctors f)))) is`;
  lh_check "LH_COPY_FIELD_PATH" LH_COPY_FIELD_PATH
    `!k:num->A->bool w y e l limit sigs m r cap ps h gs us qs f j d rho.
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_prepared e /\ lh_indexed e /\ lh_same_keys e sigs /\ lh_vocab e SUBSET lh_vocab sigs /\
    lh_agrees (lh_vocab e) w y /\ lh_ctor_data k w e /\ lh_live k sigs y /\
    lh_copy_guards e sigs m r cap ps h (lh_nested gs us qs) /\
    MEM f gs /\ j < LENGTH (lh_ctors f) /\ lh_fits k y r ps d /\
    list_of_seq rho m = list_of_seq r m
    ==> ?is. lh_class_path k y rho d
        (lh_fields (lh_special_ctor ps us qs (EL j (lh_ctors f)))) is`;
  lh_check "LH_PACK_FIELD_PATH" LH_PACK_FIELD_PATH
    `!k:num->A->bool w y e m r cap fs ks hits wide vs packs out q roots bundles xs d l limit rho i j.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\ list_of_seq rho m = list_of_seq r m /\
    i < LENGTH wide /\ j < LENGTH (lh_ctors (lh_owner (EL i vs)))
    ==> ?is. lh_class_path k y rho d (lh_fields (EL j (lh_ctors (lh_spec (EL i vs))))) is`;
  lh_check "LH_PACK_FIELDS" LH_PACK_FIELDS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y l limit rho.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\ list_of_seq rho m = list_of_seq r m
    ==> !z. z IN lh_row_range vs ==>
        let c = lh_row_ctor vs z in
        (?is. lh_class_path k y rho d (lh_fields c) is) /\
        (!p ys. lh_written_at k u r d wide vs p z ys <=>
             FST p = lh_row_index vs z /\ SND (lh_ctor_meaning k y rho d c) (SND p) ys)`;
  lh_check "LH_PACK_RECOVER" LH_PACK_RECOVER
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho l limit.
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
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m
    ==> !j. j IN lh_row_range vs ==>
        let a = lh_row_ctor vs j in
        (?is. lh_class_path k y rho d (lh_fields a) is) /\
        (!ys endd. lh_walk_fields k y rho d (lh_fields a) ys endd ==>
          let z = lh_row_index vs j,MAP (lh_eval k y rho endd) (lh_results a) in
          lh_written_at k u r d wide vs z j ys /\
          ?s f. lh_applicable sys (s,f) /\ lh_row_number k s = j /\
                lh_shape_index k ev d (lh_row_index vs) result s = z /\
                lh_stored k ev d rows s f F = ys)`;;
