(* Audit every closed result and compare each proved statement. *)
let () =
  let results =
    [LH_PRIVATE_LIST; LH_FRONT; LH_PRIVATE_FRONT; LH_EXPAND_FRONT; LH_PRIVATE_FRONTS;
     LH_MAP_FLAT; LH_FRONT_ORDER; LH_ROOT_TABLE; LH_ROOT_LIVE; LH_ROOT_VIEW; LH_FORM_CLOSE;
     LH_SPECIAL_VALUE; LH_SPECIAL_PREFIX; LH_FRONT_NAMES; LH_PRIVATE_AT; LH_PRIVATE_FRESH;
     LH_PRIVATE_BINDERS; LH_FRONT_SIGNATURES; LH_ALIAS_TABLE; LH_ALIAS_KEY; LH_ALIAS_AGREES;
     LH_ALIAS_CALL; LH_VISIT_OWNER; LH_WALK_OWNER; LH_HIT_OWNER; LH_RENAMING;
     LH_RENAMING_EXISTS; LH_RENAMING_ORDER; LH_PRIVATE_VALUE; LH_SIGS_IN_SCOPE; LH_ALIAS_LIVE;
     LH_ALIAS_HITS; LH_COMPARISON_TABLE; LH_COMPARISON_LIVE; LH_APPLY_TELESCOPE;
     LH_HEADER_MEMBER; LH_HEADER_RUN; LH_LOADED_CODE; LH_LOADED_COMPLETE; LH_DESCRIPTOR_CODE;
     LH_DESCRIPTOR_CLASS; LH_DESCRIPTOR_ROOT; LH_DESCRIPTOR_EL; LH_COMPARISON_INPUTS;
     LH_COMPARISON_ROW; LH_ADDRESS; LH_COPY_ADDRESS; LH_ADDRESS_ORDER; LH_ORIGIN_AT;
     LH_ADDRESS_CALL; LH_COMPARISON_PUBLIC; LH_ROOT_FRONT; LH_ROOT_KEY; LH_COMPARISON_ROOT;
     LH_FIELD_BINDERS; LH_SPECIAL_BINDERS; LH_SPECIAL_HITS; LH_SPECIALIZED_PARALLEL; LH_ROOT_FIELDS] in
  if List.length results <> 59 || List.length (List.sort_uniq compare results) <> 59
  then failwith "Stage 14 specialization inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 specialization result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_EXPAND_FRONT" LH_EXPAND_FRONT
    `!a e s p q ren b. lh_expand_fam e s p q ren a b ==>
    lh_front b = (ren (lh_name a),lh_pars a,lh_indices a,lh_height a)`;
  lh_check "LH_PRIVATE_FRONTS" LH_PRIVATE_FRONTS
    `!key ps e s p q bs.
    ALL2 (lh_expand_fam e s p q (q key)) (lh_bundle ps key) bs
    ==> MAP (lh_private_front ps) (lh_sibling_list q key) = MAP lh_front bs`;
  lh_check "LH_MAP_FLAT" LH_MAP_FLAT
    `!xs:A list f:A->B list g:B->C.
    MAP g (lh_concat_map f xs) = lh_concat_map (\x. MAP g (f x)) xs`;
  lh_check "LH_FRONT_ORDER" LH_FRONT_ORDER
    `!fs roots e s p q ps keys bundles.
    ALL2 (lh_expand_fam e s p q I) fs roots /\
    ALL2 (\key bs. ALL2 (lh_expand_fam e s p q (q key)) (lh_bundle ps key) bs)
         keys bundles
    ==> MAP lh_front (APPEND roots (lh_concat_map I bundles)) =
        APPEND (MAP lh_front fs)
               (MAP (lh_private_front ps) (lh_concat_map (lh_sibling_list q) keys))`;
  lh_check "LH_ROOT_LIVE" LH_ROOT_LIVE
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_root_table k w e m r cap fs wide ps h vs in
        let f = lh_expanded_code k w e m r cap wide ps h vs in
        lh_agrees (lh_vocab e) w v /\ lh_live k (APPEND e (lh_permit r (lh_headers m fs))) v /\
        (!i xs d ys. i < LENGTH fs /\ lh_walk_fields k w r (\j. lh_star k) ps xs d /\
          lh_index_domain k w r d fs (i,ys) ==>
          lh_run_args k (v (lh_global (lh_name (EL i fs)) (list_of_seq r m)) [])
                        (APPEND xs ys) = f d (i,ys))`;
  lh_check "LH_ROOT_VIEW" LH_ROOT_VIEW
    `!e m r cap fs ps h ks hits wide vs i.
    lh_expansion e m r cap fs ps h ks hits wide vs /\ i < LENGTH fs
    ==> i < LENGTH vs /\ lh_original_view m ps (EL i fs) (EL i vs)`;
  lh_check "LH_FORM_CLOSE" LH_FORM_CLOSE
    `!es k:num->A->bool w e m r cap g z j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es /\
    (!d. lh_fits k w r (APPEND g es) d ==> lh_eval k w r d z IN lh_class k j)
    ==> ?i. !d. lh_fits k w r g d ==> lh_eval k w r d (lh_close es z) IN lh_class k i`;
  lh_check "LH_SPECIAL_PREFIX" LH_SPECIAL_PREFIX
    `!k:num->A->bool v e sigs m r cap ps us qs f.
    let a = lh_special ps us qs f in
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_realization k v sigs m r cap /\
    lh_binders ps /\ lh_derives e m r cap (lh_ctx ps) /\
    lh_binders (lh_indices a) /\ lh_n2 e m r cap ps (lh_indices a) /\
    lh_k52 sigs m r cap ps us qs f ==>
    lh_special_value k v r ps us qs f IN lh_el k (lh_eval k v r (\j. lh_star k) (lh_header a)) /\
    (!xs d. lh_walk_fields k v r (\j. lh_star k) ps xs d ==>
       lh_run_args k (lh_special_value k v r ps us qs f) xs =
       lh_eval k v r d (lh_call (lh_name f) us qs))`;
  lh_check "LH_FRONT_NAMES" LH_FRONT_NAMES
    `!wide fs ps links.
    MAP lh_front wide = APPEND (MAP lh_front fs) (MAP (lh_private_front ps) links)
    ==> MAP lh_name wide = APPEND (MAP lh_name fs) (MAP FST links)`;
  lh_check "LH_PRIVATE_AT" LH_PRIVATE_AT
    `!q keys c us qs f.
    MEM (c,us,qs,f) (lh_concat_map (lh_sibling_list q) keys) <=>
    ?gs. MEM (lh_nested gs us qs) keys /\ MEM f gs /\
         c = q (lh_nested gs us qs) (lh_name f)`;
  lh_check "LH_PRIVATE_FRESH" LH_PRIVATE_FRESH
    `!e m r wide fs ps links.
    lh_fresh e (lh_names wide) /\
    MAP lh_front wide = APPEND (MAP lh_front fs) (MAP (lh_private_front ps) links)
    ==> PAIRWISE (\i j. ~(i = j)) (MAP FST links) /\
        (!x. MEM x links ==> lh_fresh (APPEND e (lh_permit r (lh_headers m fs))) [FST x])`;
  lh_check "LH_PRIVATE_BINDERS" LH_PRIVATE_BINDERS
    `!e m r cap wide fs ps h links c us qs f.
    lh_check_families e m r cap wide ps h /\
    MAP lh_front wide = APPEND (MAP lh_front fs) (MAP (lh_private_front ps) links) /\
    MEM (c,us,qs,f) links
    ==> lh_binders (lh_indices (lh_special ps us qs f))`;
  lh_check "LH_FRONT_SIGNATURES" LH_FRONT_SIGNATURES
    `!wide fs ps links m c n a.
    MAP lh_front wide = APPEND (MAP lh_front fs) (MAP (lh_private_front ps) links) /\
    MEM (lh_sig c n a) (lh_headers m wide)
    ==> n = m /\ (MEM (lh_sig c m a) (lh_headers m fs) \/
        ?us qs f. MEM (c,us,qs,f) links /\ a = lh_header (lh_special ps us qs f))`;
  lh_check "LH_ALIAS_KEY" LH_ALIAS_KEY
    `!k:num->A->bool v m r ps links c us qs f.
    PAIRWISE (\i j. ~(i = j)) (MAP FST links) /\ MEM (c,us,qs,f) links
    ==> lh_alias_table k v m r ps links (lh_global c (list_of_seq r m)) [] =
        lh_special_value k v r ps us qs f`;
  lh_check "LH_ALIAS_AGREES" LH_ALIAS_AGREES
    `!k:num->A->bool v e m r ps links.
    lh_prepared e /\ (!x. MEM x links ==> lh_fresh e [FST x])
    ==> lh_agrees (lh_vocab e) v (lh_alias_table k v m r ps links)`;
  lh_check "LH_ALIAS_CALL" LH_ALIAS_CALL
    `!k:num->A->bool v sigs m r cap ps links c us qs f xs d.
    let u = lh_alias_table k v m r ps links in
    PAIRWISE (\i j. ~(i = j)) (MAP FST links) /\ MEM (c,us,qs,f) links /\
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) v u /\
    lh_k52 sigs m r cap ps us qs f /\ lh_walk_fields k v r (\j. lh_star k) ps xs d /\
    lh_run_args k (lh_special_value k v r ps us qs f) xs =
      lh_eval k v r d (lh_call (lh_name f) us qs)
    ==> lh_eval k u r d (lh_call c (lh_formals m) (lh_vars (LENGTH ps) 0)) =
        lh_eval k u r d (lh_call (lh_name f) us qs)`;
  lh_check "LH_VISIT_OWNER" LH_VISIT_OWNER
    `!e s p q d f us xs ys gs ts qs c j zs.
    MEM (lh_found (lh_nested gs ts qs) c j zs) (FST (lh_visit e s p q d f us xs ys))
    ==> MEM c (MAP lh_name gs)`;
  lh_check "LH_WALK_OWNER" LH_WALK_OWNER
    `!t e s p q d xs ys gs us qs c j zs.
    MEM (lh_found (lh_nested gs us qs) c j zs) (FST (lh_walk e s p q d xs ys t))
    ==> MEM c (MAP lh_name gs)`;
  lh_check "LH_HIT_OWNER" LH_HIT_OWNER
    `!e s p q fs ps keys hits gs us qs c j zs.
    lh_discovery e s p q fs ps keys hits /\
    MEM (lh_found (lh_nested gs us qs) c j zs) hits
    ==> ?f. MEM f gs /\ c = lh_name f`;
  lh_check "LH_RENAMING_EXISTS" LH_RENAMING_EXISTS
    `!e m r cap fs ps h keys hits wide vs.
    lh_expansion e m r cap fs ps h keys hits wide vs
    ==> ?q roots bundles. lh_renaming e m fs ps keys hits wide q roots bundles`;
  lh_check "LH_RENAMING_ORDER" LH_RENAMING_ORDER
    `!e m fs ps keys hits wide q roots bundles.
    lh_renaming e m fs ps keys hits wide q roots bundles
    ==> MAP lh_front wide = APPEND (MAP lh_front fs)
          (MAP (lh_private_front ps) (lh_concat_map (lh_sibling_list q) keys))`;
  lh_check "LH_PRIVATE_VALUE" LH_PRIVATE_VALUE
    `!k:num->A->bool v e m r cap fs ps h ks hits wide vs q links c us qs f.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e v /\ lh_live k sigs v /\
    lh_check_families e m r cap wide ps h /\ lh_derives e m r cap (lh_ctx ps) /\
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    MAP lh_front wide = APPEND (MAP lh_front fs) (MAP (lh_private_front ps) links) /\
    links = lh_concat_map (lh_sibling_list q) ks /\ MEM (c,us,qs,f) links
    ==> lh_k52 sigs m r cap ps us qs f /\
        lh_special_value k v r ps us qs f IN
          lh_el k (lh_eval k v r (\j. lh_star k) (lh_header (lh_special ps us qs f))) /\
        (!xs d. lh_walk_fields k v r (\j. lh_star k) ps xs d ==>
          lh_run_args k (lh_special_value k v r ps us qs f) xs =
          lh_eval k v r d (lh_call (lh_name f) us qs))`;
  lh_check "LH_SIGS_IN_SCOPE" LH_SIGS_IN_SCOPE
    `!k:num->A->bool v e m r fs c a s.
    lh_live k (APPEND e (lh_permit r (lh_headers m fs))) v /\
    MEM (lh_sig c m a) (lh_headers m fs)
    ==> lh_meets k v s (lh_value_req c (list_of_seq r m) a)`;
  lh_check "LH_ALIAS_LIVE" LH_ALIAS_LIVE
    `!k:num->A->bool v u e m r cap fs wide ps h links.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_live k e v /\ lh_indexed e /\ lh_live k sigs v /\ lh_agrees (lh_vocab sigs) v u /\
    lh_check_families e m r cap wide ps h /\
    MAP lh_front wide = APPEND (MAP lh_front fs) (MAP (lh_private_front ps) links) /\
    (!c us qs f. MEM (c,us,qs,f) links ==>
      u (lh_global c (list_of_seq r m)) [] IN
        lh_el k (lh_eval k v r (\j. lh_star k) (lh_header (lh_special ps us qs f))))
    ==> lh_live k (APPEND e (lh_permit r (lh_headers m wide))) u`;
  lh_check "LH_ALIAS_HITS" LH_ALIAS_HITS
    `!k:num->A->bool u e m r ps fs q ks hits d.
    let p = (lh_formals m,LENGTH ps) in
    lh_discovery e (MAP lh_name fs) p q fs ps ks hits /\
    (!gs us qs f. MEM (lh_nested gs us qs) ks /\ MEM f gs ==>
      lh_eval k u r d
        (lh_call (q (lh_nested gs us qs) (lh_name f)) (lh_formals m) (lh_vars (LENGTH ps) 0)) =
      lh_eval k u r d (lh_call (lh_name f) us qs))
    ==> ALL (lh_hit_value k u r d p q) hits`;
  lh_check "LH_COMPARISON_LIVE" LH_COMPARISON_LIVE
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles
    ==> let v = lh_root_table k w e m r cap fs wide ps h vs in
        let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v u /\
        lh_live k (APPEND e (lh_permit r (lh_headers m wide))) u /\
        (!xs d. lh_walk_fields k w r (\j. lh_star k) ps xs d ==>
          ALL (lh_hit_value k u r d (lh_formals m,LENGTH ps) q) hits /\
          (!gs us qs f. MEM (lh_nested gs us qs) ks /\ MEM f gs ==>
            lh_eval k u r d (lh_call (q (lh_nested gs us qs) (lh_name f))
              (lh_formals m) (lh_vars (LENGTH ps) 0)) =
            lh_eval k u r d (lh_call (lh_name f) us qs)))`;
  lh_check "LH_APPLY_TELESCOPE" LH_APPLY_TELESCOPE
    `!es k:num->A->bool w e m r cap g z j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es /\
    (!d. lh_fits k w r (APPEND g es) d ==> lh_eval k w r d z IN lh_class k j)
    ==> !d xs u y. lh_fits k w r g d /\ lh_walk_fields k w r d es xs u /\
       y IN lh_el k (lh_eval k w r d (lh_close es z))
       ==> lh_run_args k y xs IN lh_el k (lh_eval k w r u z)`;
  lh_check "LH_HEADER_MEMBER" LH_HEADER_MEMBER
    `!k:num->A->bool v e m r cap fs ps h i.
    lh_live k (APPEND e (lh_permit r (lh_headers m fs))) v /\
    lh_check_families e m r cap fs ps h /\ i < LENGTH fs ==>
    v (lh_global (lh_name (EL i fs)) (list_of_seq r m)) [] IN
      lh_el k (lh_eval k v r (\j. lh_star k) (lh_header (EL i fs)))`;
  lh_check "LH_HEADER_RUN" LH_HEADER_RUN
    `!k:num->A->bool v e m r cap fs ps h i xs d ys.
    oc_sizes k /\ lh_realization k v e m r cap /\
    lh_live k (APPEND e (lh_permit r (lh_headers m fs))) v /\
    lh_check_families e m r cap fs ps h /\
    lh_walk_fields k v r (\j. lh_star k) ps xs d /\ lh_index_domain k v r d fs (i,ys)
    ==> lh_run_args k (v (lh_global (lh_name (EL i fs)) (list_of_seq r m)) []) (APPEND xs ys)
        IN lh_class k (lh_leval r h)`;
  lh_check "LH_LOADED_COMPLETE" LH_LOADED_COMPLETE
    `!k:num->A->bool v e m r cap fs ps h xs d fallback.
    oc_sizes k /\ lh_realization k v e m r cap /\
    lh_live k (APPEND e (lh_permit r (lh_headers m fs))) v /\
    lh_check_families e m r cap fs ps h /\
    lh_walk_fields k v r (\j. lh_star k) ps xs d /\
    (!q. fallback q IN lh_class k (lh_leval r h))
    ==> lh_completes k v r m fs ps d (lh_loaded_code k v r m fs xs d fallback) /\
        (!q. lh_loaded_code k v r m fs xs d fallback q IN lh_class k (lh_leval r h))`;
  lh_check "LH_DESCRIPTOR_CLASS" LH_DESCRIPTOR_CLASS
    `!k:num->A->bool w v e m r cap wide ps h vs d q.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e (APPEND e (lh_permit r (lh_headers m wide))) m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs
    ==> lh_descriptor_code k w v e m r cap wide ps h vs d q IN lh_class k (lh_leval r h)`;
  lh_check "LH_DESCRIPTOR_ROOT" LH_DESCRIPTOR_ROOT
    `!k:num->A->bool w v e m r cap fs ps h ks hits wide vs d i ys.
    lh_expansion e m r cap fs ps h ks hits wide vs /\ i < LENGTH fs ==>
    lh_descriptor_code k w v e m r cap wide ps h vs d (i,ys) =
    lh_expanded_code k w e m r cap wide ps h vs d (i,ys)`;
  lh_check "LH_DESCRIPTOR_EL" LH_DESCRIPTOR_EL
    `!k:num->A->bool w v e m r cap wide ps h vs d q.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e (APPEND e (lh_permit r (lh_headers m wide))) m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs
    ==> lh_el k (lh_descriptor_code k w v e m r cap wide ps h vs d q) =
        lh_el k (lh_expanded_code k w e m r cap wide ps h vs d q)`;
  lh_check "LH_COMPARISON_INPUTS" LH_COMPARISON_INPUTS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) (lh_pars (HD fs)) xs d
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_root_table k w e m r cap fs wide ps h vs in
        let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
        let code = lh_loaded_code k u r m wide xs d c in
        lh_agrees (lh_vocab e) w u /\ lh_realization k u e m r cap /\
        lh_realization k u (APPEND e (lh_permit r (lh_headers m wide))) m r cap /\
        lh_fits k u r ps d /\ lh_completes k u r m wide ps d code /\
        (!i. code i IN lh_class k (lh_leval r h)) /\
        ALL (lh_hit_value k u r d (lh_formals m,LENGTH ps) q) hits`;
  lh_check "LH_COMPARISON_ROW" LH_COMPARISON_ROW
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d z.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) (lh_pars (HD fs)) xs d /\ z IN lh_row_range vs
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let orig = lh_root_table k w e m r cap fs wide ps h vs in
        let v = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        let c = lh_descriptor_code k w orig e m r cap wide ps h vs d in
        let code = lh_loaded_code k v r m wide xs d c in
        let exp = APPEND e (lh_permit r (lh_headers m wide)) in
        let pick = lh_pick_row e exp m r cap wide ps h vs in
        let slots = FST (lh_at_row vs pick z) and ev = lh_eval k w r in
        let fields = lh_fields (EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide))) in
        (!x. x IN lh_choices k ev d slots ==>
          let b = code o lh_port_target k ev d slots 0 x in
          lh_wired k ev d slots 0 x b /\
          (!ys. lh_actual_fields k ev d slots 0 x b ys <=>
             lh_match_given k slots x ys /\ ?u. lh_walk_fields k v r d fields ys u)) /\
        (!ys u. lh_walk_fields k v r d fields ys u ==>
           lh_index_at (lh_eval k v r) u (lh_row_index vs z) (lh_results (lh_row_ctor vs z)) =
           lh_index_at ev (lh_extend_tuple k d (lh_field_tuple k slots ys))
             (lh_row_index vs z) (SND (lh_at_row vs pick z)))`;
  lh_check "LH_COPY_ADDRESS" LH_COPY_ADDRESS
    `!key ps vs q. lh_copy_view ps key vs ==>
    MAP SND (lh_sibling_list q key) = MAP lh_address vs`;
  lh_check "LH_ADDRESS_ORDER" LH_ADDRESS_ORDER
    `!e m r cap fs ps h ks hits wide vs q.
    lh_expansion e m r cap fs ps h ks hits wide vs ==>
    MAP lh_address vs = APPEND
      (MAP (\f. (lh_formals m,lh_vars (LENGTH ps) 0,f)) fs)
      (MAP SND (lh_concat_map (lh_sibling_list q) ks))`;
  lh_check "LH_ORIGIN_AT" LH_ORIGIN_AT
    `!fs m ps links wide vs i.
    MAP lh_name wide = APPEND (MAP lh_name fs) (MAP FST links) /\
    MAP lh_address vs = APPEND
      (MAP (\f. (lh_formals m,lh_vars (LENGTH (ps:lh_entry list)) 0,f)) fs)
      (MAP SND links) /\ i < LENGTH wide
    ==> i < LENGTH vs /\
        (if i < LENGTH fs then
           lh_name (EL i wide) = lh_name (EL i fs) /\
           lh_address (EL i vs) = (lh_formals m,lh_vars (LENGTH ps) 0,EL i fs)
         else MEM (lh_name (EL i wide),lh_address (EL i vs)) links)`;
  lh_check "LH_ADDRESS_CALL" LH_ADDRESS_CALL
    `!k:num->A->bool u e m r cap fs ps h ks hits wide vs q roots bundles d i.
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ i < LENGTH wide /\
    (!gs us qs f. MEM (lh_nested gs us qs) ks /\ MEM f gs ==>
      lh_eval k u r d
        (lh_call (q (lh_nested gs us qs) (lh_name f)) (lh_formals m) (lh_vars (LENGTH ps) 0)) =
      lh_eval k u r d (lh_call (lh_name f) us qs))
    ==> let a = EL i vs in
        lh_eval k u r d (lh_call (lh_name (EL i wide)) (lh_formals m) (lh_vars (LENGTH ps) 0)) =
        lh_eval k u r d (lh_call (lh_name (lh_owner a)) (lh_levels a) (lh_fixed_args a))`;
  lh_check "LH_COMPARISON_PUBLIC" LH_COMPARISON_PUBLIC
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i ys.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k u r d wide (i,ys)
    ==> let v = lh_root_table k w e m r cap fs wide ps h vs in
        let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
        let code = lh_loaded_code k u r m wide xs d c and a = EL i vs in
        code (i,ys) = lh_run_args k
          (lh_eval k u r d (lh_call (lh_name (lh_owner a)) (lh_levels a) (lh_fixed_args a))) ys`;
  lh_check "LH_ROOT_FRONT" LH_ROOT_FRONT
    `!e m fs ps keys hits wide q roots bundles i.
    lh_renaming e m fs ps keys hits wide q roots bundles /\ i < LENGTH fs
    ==> i < LENGTH wide /\ lh_name (EL i wide) = lh_name (EL i fs) /\
        lh_indices (EL i wide) = lh_indices (EL i fs)`;
  lh_check "LH_ROOT_KEY" LH_ROOT_KEY
    `!e m r fs i. i < LENGTH fs ==>
    lh_global (lh_name (EL i fs)) (list_of_seq r m) IN
      lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))`;
  lh_check "LH_COMPARISON_ROOT" LH_COMPARISON_ROOT
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i ys.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ i < LENGTH fs
    ==> let v = lh_root_table k w e m r cap fs wide ps h vs in
        let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
        lh_loaded_code k u r m wide xs d c (i,ys) = c (i,ys)`;
  lh_check "LH_FIELD_BINDERS" LH_FIELD_BINDERS
    `!e m r cap fs ps h a c.
    lh_check_families e m r cap fs ps h /\ MEM a fs /\ MEM c (lh_ctors a)
    ==> lh_binders (lh_fields c)`;
  lh_check "LH_SPECIAL_BINDERS" LH_SPECIAL_BINDERS
    `!a ps us qs. lh_binders (lh_fields a) ==>
    lh_binders (lh_fields (lh_special_ctor ps us qs a))`;
  lh_check "LH_SPECIAL_HITS" LH_SPECIAL_HITS
    `!k:num->A->bool u e m r fs ps ks hits q d gs us qs f a.
    let p = (lh_formals m,LENGTH ps) in
    lh_discovery e (MAP lh_name fs) p q fs ps ks hits /\
    ALL (lh_hit_value k u r d p q) hits /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs /\ MEM a (lh_ctors f)
    ==> ALL (lh_hit_value k u r d p q)
          (FST (lh_walk e (MAP lh_name fs) p q 0 [] []
             (lh_close (lh_fields (lh_special_ctor ps us qs a)) (lh_sort_tm lh_zero))))`;
  lh_check "LH_SPECIALIZED_PARALLEL" LH_SPECIALIZED_PARALLEL
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles
     xs d gs us qs f a g b.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let p = (lh_formals m,LENGTH ps) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs /\ MEM a (lh_ctors f) /\
    lh_binders (lh_fields a) /\ MEM g wide /\ MEM b (lh_ctors g) /\
    lh_expand_ctor e (MAP lh_name fs) p q (q (lh_nested gs us qs))
                   (lh_special_ctor ps us qs a) b
    ==> let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        let s = lh_leval r o lh_actuals us and z = lh_eval k u r d o lh_feed lh_var qs in
        lh_parallel k u s z (lh_fields a) u r d (lh_fields b)
          (\v. MAP (lh_eval k u s v) (lh_results a))
          (\v. MAP (lh_eval k u r v) (lh_results b))`;
  lh_check "LH_ROOT_FIELDS" LH_ROOT_FIELDS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles
     xs d f a g b.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let p = (lh_formals m,LENGTH ps) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    MEM f fs /\ MEM a (lh_ctors f) /\ MEM g wide /\ MEM b (lh_ctors g) /\
    lh_expand_ctor e (MAP lh_name fs) p q I a b
    ==> let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        lh_parallel k u r d (lh_fields a) u r d (lh_fields b)
          (\v. MAP (lh_eval k u r v) (lh_results a))
          (\v. MAP (lh_eval k u r v) (lh_results b))`;;
