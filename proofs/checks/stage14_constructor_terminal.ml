(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_RESTORED_FIBRE; LH_OWNER_LAWS; LH_RESULT_TERM;
     LH_CTOR_BODY; LH_CONSTRUCTOR; LH_PREFIX_SUPPLIES;
     LH_ROOT_DECL; LH_CUT_WALK; LH_OWNER_ARGUMENTS;
     LH_RESULT_WALK; LH_RESTORED_CASES; LH_OWNER_INTRO;
     LH_READ_BELOW_FIELDS; LH_READ_SAME; LH_CTOR_FACTS;
     LH_CTOR_END; LH_CONSTRUCTOR_TERMINAL; LH_SIMPLE_OWNER_LAWS;
     LH_SIMPLE_CONSTRUCTOR] in
  if List.length results <> 19 || List.length (List.sort_uniq compare results) <> 19
  then failwith "stage 14 constructor_terminal inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 constructor_terminal result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PREFIX_SUPPLIES" LH_PREFIX_SUPPLIES
    `!k:num->A->bool w e m r cap g d c us xs t.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    lh_prefix e m r cap (lh_derives e m r cap) g c us xs t
    ==> lh_supplied_prefix k w e m r cap d c us xs t`;
  lh_check "LH_ROOT_DECL" LH_ROOT_DECL
    `!e m fs f b j r cap us a.
    lh_fresh e (lh_names fs) /\ MEM f fs /\
    lh_decl (APPEND e (lh_permit b (lh_headers m fs))) j r cap (lh_name f) us a
    ==> a = lh_inst (lh_actuals us) (lh_header f)`;
  lh_check "LH_CUT_WALK" LH_CUT_WALK
    `!ps k:num->A->bool w r d xs ds ys u.
    LENGTH xs = LENGTH ps /\
    lh_walk_fields k w r d (APPEND ps ds) (APPEND xs ys) u
    ==> ?p. lh_walk_fields k w r d ps xs p /\ lh_walk_fields k w r p ds ys u`;
  lh_check "LH_OWNER_ARGUMENTS" LH_OWNER_ARGUMENTS
    `!k:num->A->bool w v e r b cap ps h f d us xs js t.
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w v /\
    lh_header_ok e (LENGTH us) b cap ps h f /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH js = LENGTH (lh_indices f) /\
    lh_supplied k v r d (lh_inst (lh_actuals us) (lh_header f)) (APPEND xs js) t
    ==> ?u. lh_walk_fields k w b (\i. lh_star k) ps (MAP (lh_eval k v r d) xs) u /\
             lh_index_spine k (lh_eval k w b) u (lh_indices f) (MAP (lh_eval k v r d) js)`;
  lh_check "LH_RESULT_WALK" LH_RESULT_WALK
    `!k:num->A->bool w v e m r cap fs ps h f g d qs js t.
    let env = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v env m r cap /\ lh_check_families e m r cap fs ps h /\
    MEM f fs /\ lh_fits k v r g d /\
    LENGTH qs = LENGTH (lh_pars f) /\ LENGTH js = LENGTH (lh_indices f) /\
    lh_prefix env m r cap (lh_derives env m r cap) g (lh_name f) (lh_formals m)
       (APPEND qs js) t
    ==> ?u. lh_walk_fields k w r (\i. lh_star k) ps (MAP (lh_eval k v r d) qs) u /\
             lh_index_spine k (lh_eval k w r) u (lh_indices f) (MAP (lh_eval k v r d) js)`;
  lh_check "LH_RESTORED_CASES" LH_RESTORED_CASES
    `!k:num->A->bool h f ns xs js cs a.
    oc_sizes k /\ lh_restored_fibre k h f ns xs js cs a
    ==> a IN lh_class k h /\
        (!z. z IN lh_el k a <=>
          ?j ys. j < LENGTH cs /\ SND (EL j cs) js ys /\ z = lh_make k h a j ys) /\
        (!j ys. 0 < h /\ ALL (lh_valid k) ys ==>
          lh_public_node k (lh_make k h a j ys) f j ys /\
          (!i. lh_select_field k i (lh_make k h a j ys) = EL i ys))`;
  lh_check "LH_OWNER_INTRO" LH_OWNER_INTRO
    `!k:num->A->bool w v e m r cap fs ps h f j c xs d u ys p js.
    let a = lh_run_args k (v (lh_global (lh_name f) (list_of_seq r m)) []) (APPEND xs js) in
    oc_sizes k /\ lh_check_families e m r cap fs ps h /\ MEM f fs /\
    j < LENGTH (lh_ctors f) /\ EL j (lh_ctors f) = c /\
    lh_owner_laws k w v m r ps h f /\
    lh_walk_fields k w r (\i. lh_star k) ps xs d /\
    lh_index_spine k (lh_eval k w r) d (lh_indices f) js /\
    (!i. i < LENGTH (lh_pars f) ==> d i = u i) /\
    lh_walk_fields k v r u (lh_fields c) ys p /\ MAP (lh_eval k v r p) (lh_results c) = js
    ==> lh_restored_fibre k (lh_leval r h) (lh_name f) (list_of_seq r m) xs js
          (lh_ctor_meanings k v r u f) a /\
        a IN lh_class k (lh_leval r h) /\
        lh_make k (lh_leval r h) a j ys IN lh_el k a`;
  lh_check "LH_READ_BELOW_FIELDS" LH_READ_BELOW_FIELDS
    `!ds k:num->A->bool v r u ys p n.
    lh_walk_fields k v r u ds ys p ==>
    MAP (lh_eval k v r p) (lh_vars n (LENGTH ds)) = REVERSE (list_of_seq u n)`;
  lh_check "LH_READ_SAME" LH_READ_SAME
    `!ps k:num->A->bool w r d u p.
    lh_walk_fields k w r p ps (REVERSE (list_of_seq u (LENGTH ps))) d
    ==> !i. i < LENGTH ps ==> d i = u i`;
  lh_check "LH_CTOR_FACTS" LH_CTOR_FACTS
    `!e m r cap fs ps h f j c qs ds js.
    let env = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_check_families e m r cap fs ps h /\ MEM f fs /\
    j < LENGTH (lh_ctors f) /\ EL j (lh_ctors f) = lh_con c qs ds js
    ==> lh_binders (APPEND qs ds) /\ lh_n2 env m r cap [] (APPEND qs ds) /\
        LENGTH (lh_pars f) = LENGTH ps /\ LENGTH qs = LENGTH ps /\
        LENGTH js = LENGTH (lh_indices f) /\
        lh_prefix env m r cap (lh_derives env m r cap) (APPEND qs ds)
          (lh_name f) (lh_formals m)
          (APPEND (lh_vars (LENGTH ps) (LENGTH ds)) js) (lh_sort_tm (lh_height f))`;
  lh_check "LH_CTOR_END" LH_CTOR_END
    `!k:num->A->bool w v e m r cap fs ps h f j c qs ds js p.
    let env = APPEND e (lh_permit r (lh_headers m fs)) in
    let a = lh_eval k v r p (lh_result_term m f ds js) in
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v env m r cap /\ lh_check_families e m r cap fs ps h /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\ EL j (lh_ctors f) = lh_con c qs ds js /\
    lh_owner_laws k w v m r ps h f /\ lh_fits k v r (APPEND qs ds) p
    ==> lh_restored_fibre k (lh_leval r h) (lh_name f) (list_of_seq r m)
          (MAP (lh_eval k v r p) (lh_vars (LENGTH ps) (LENGTH ds)))
          (MAP (lh_eval k v r p) js)
          (lh_ctor_meanings k v r (\i. p (LENGTH ds + i)) f) a /\
        a IN lh_class k (lh_leval r h) /\
        lh_ctor_body k v m r h f j ds js p IN lh_el k a`;
  lh_check "LH_CONSTRUCTOR_TERMINAL" LH_CONSTRUCTOR_TERMINAL
    `!k:num->A->bool w v e m r cap fs ps h f j c qs ds js.
    let env = APPEND e (lh_permit r (lh_headers m fs)) in
    let op = lh_constructor k v m r h f j (lh_con c qs ds js) in
    let typ = lh_eval k v r (\i. lh_star k) (lh_con_type m f (lh_con c qs ds js)) in
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v env m r cap /\ lh_check_families e m r cap fs ps h /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\ EL j (lh_ctors f) = lh_con c qs ds js /\
    lh_owner_laws k w v m r ps h f
    ==> (?i. typ IN lh_class k i) /\ op IN lh_el k typ /\
        (!p. lh_fits k v r (APPEND qs ds) p ==>
            let a = lh_eval k v r p (lh_result_term m f ds js) in
            a IN lh_class k (lh_leval r h) /\
            lh_ctor_body k v m r h f j ds js p IN lh_el k a) /\
        (!xs u ys p.
          lh_walk_fields k v r (\i. lh_star k) qs xs u /\
          lh_walk_fields k v r u ds ys p ==>
          let a = lh_eval k v r p (lh_result_term m f ds js) in
          lh_run_args k op (APPEND xs ys) = lh_make k (lh_leval r h) a j ys /\
          lh_make k (lh_leval r h) a j ys IN lh_el k a)`;
  lh_check "LH_SIMPLE_OWNER_LAWS" LH_SIMPLE_OWNER_LAWS
    `!k:num->A->bool raw next limit history m r cap fs ks hits wide vs packs out f y.
    let handler = lh_with_roots k next and e = lh_record_run [] history in
    let w = lh_prefix_table k raw handler history in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    lh_prefix_ready k raw handler limit history /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    (lh_leval r h = 0 ==> ks = []) /\ MEM f fs /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
    ==> lh_owner_laws k w y m r ps h f`;
  lh_check "LH_SIMPLE_CONSTRUCTOR" LH_SIMPLE_CONSTRUCTOR
    `!k:num->A->bool raw next limit history m r cap fs ks hits wide vs packs out f j c qs ds js.
    let handler = lh_with_roots k next and e = lh_record_run [] history in
    let w = lh_prefix_table k raw handler history in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let op = lh_constructor k v m r h f j (lh_con c qs ds js) in
    let typ = lh_eval k v r (\i. lh_star k) (lh_con_type m f (lh_con c qs ds js)) in
    lh_prefix_ready k raw handler limit history /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    (lh_leval r h = 0 ==> ks = []) /\ MEM f fs /\
    j < LENGTH (lh_ctors f) /\ EL j (lh_ctors f) = lh_con c qs ds js
    ==> (?i. typ IN lh_class k i) /\ op IN lh_el k typ /\
        (!xs u ys p.
          lh_walk_fields k v r (\i. lh_star k) qs xs u /\
          lh_walk_fields k v r u ds ys p ==>
          let a = lh_eval k v r p (lh_result_term m f ds js) in
          lh_run_args k op (APPEND xs ys) = lh_make k (lh_leval r h) a j ys /\
          lh_make k (lh_leval r h) a j ys IN lh_el k a)`;;
