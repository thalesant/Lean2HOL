(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_NONEMPTY_FAMILY; LH_IFF_FAMILY; LH_PROPEXT_TYPE;
     LH_CHOICE_TYPE; LH_QUOT_SOUND_TYPE; LH_USUAL_CASE;
     LH_USUAL_SHAPE; LH_USUAL_WITNESS; LH_USUAL_KEY;
     LH_USUAL_PROVIDE; LH_USUAL_RAW; LH_ONLY_USUAL;
     LH_SEPARATION_LAWS; LH_INTERPRETATION; LH_OTHER_TESTS;
     LH_MONO_FIBRE; LH_NONEMPTY_PREFIX; LH_IFF_PREFIX;
     LH_CHOICE_POSTULATE_AT; LH_PROPEXT_AT; LH_QUOT_SOUND_AT;
     LH_HISTORY_QUOTIENT_ENTRIES; LH_USUAL_EXISTS; LH_USUAL_SHAPES;
     LH_USUAL_TEST; LH_INV_AT_END; LH_USUAL_INSTANCES;
     LH_NO_EXTRA_TESTS; LH_USUAL_PROGRAM; LH_MODEL_SEPARATION;
     LH_CHECKED_QUOTIENT; LH_HISTORY_COROLLARIES; LH_CHECKED_INTERPRETATION;
     LH_ADMITTED_INTERPRETATION] in
  if List.length results <> 34 || List.length (List.sort_uniq compare results) <> 34
  then failwith "stage 14 usual_interpretation inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 usual_interpretation result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_MONO_FIBRE" LH_MONO_FIBRE
    `!k:num->A->bool y e f j.
    lh_ctor_data k y e /\ lh_listed e f /\ j < LENGTH (lh_ctors f) /\
    MEM (lh_checked (lh_cname (EL j (lh_ctors f))) []) e
    ==> ?w v r. oc_sizes k /\
        v (lh_global (lh_name f) []) = y (lh_global (lh_name f) []) /\
        !xs d js. lh_walk_fields k w r (\p. lh_star k) (lh_pars f) xs d /\
          lh_index_spine k (lh_eval k w r) d (lh_indices f) js
          ==> lh_restored_fibre k (lh_leval r (lh_height f)) (lh_name f) [] xs js
              (lh_ctor_meanings k v r d f)
              (lh_run_args k (y (lh_global (lh_name f) []) []) (APPEND xs js))`;
  lh_check "LH_NONEMPTY_PREFIX" LH_NONEMPTY_PREFIX
    `!k:num->A->bool y e c d i.
    lh_ctor_data k y e /\ lh_listed e (lh_nonempty_family c d) /\ MEM (lh_checked d [i]) e
    ==> lh_inhabited_cases k i (\a. lh_app k (y (lh_global c [i]) []) a)`;
  lh_check "LH_IFF_PREFIX" LH_IFF_PREFIX
    `!k:num->A->bool y e c d.
    lh_ctor_data k y e /\ lh_listed e (lh_iff_family c d) /\ MEM (lh_checked d []) e
    ==> lh_iff_cases k (\p q. lh_app k (lh_app k (y (lh_global c []) []) p) q)`;
  lh_check "LH_CHOICE_POSTULATE_AT" LH_CHOICE_POSTULATE_AT
    `!k:num->A->bool w e c d i u.
    oc_sizes k /\ lh_ctor_data k w e /\
    lh_listed e (lh_nonempty_family c d) /\ MEM (lh_checked d [i]) e
    ==> lh_choice k i (\a. lh_app k (w (lh_global c [i]) []) a)
        IN lh_el k (lh_eval k w (lh_from_list [i]) u (lh_choice_type c))`;
  lh_check "LH_PROPEXT_AT" LH_PROPEXT_AT
    `!k:num->A->bool w e c d eq_id refl u.
    oc_sizes k /\ lh_ctor_data k w e /\
    lh_listed e (lh_iff_family c d) /\ MEM (lh_checked d []) e /\
    lh_listed e (lh_identity_family eq_id refl) /\ MEM (lh_checked refl [SUC 0]) e
    ==> lh_propext k (\p q. lh_app k (lh_app k (w (lh_global c []) []) p) q)
        IN lh_el k (lh_eval k w (lh_from_list []) u (lh_propext_type c eq_id))`;
  lh_check "LH_QUOT_SOUND_AT" LH_QUOT_SOUND_AT
    `!k:num->A->bool w e qt mk eq_id refl i u.
    oc_sizes k /\ lh_ctor_data k w e /\
    lh_listed e (lh_identity_family eq_id refl) /\ MEM (lh_checked refl [i]) e /\
    w (lh_global qt [i]) [] = lh_quot_value k i /\ w (lh_global mk [i]) [] = lh_mk_value k i
    ==> lh_quot_sound k i IN
        lh_el k (lh_eval k w (lh_from_list [i]) u (lh_quot_sound_type qt mk eq_id))`;
  lh_check "LH_HISTORY_QUOTIENT_ENTRIES" LH_HISTORY_QUOTIENT_ENTRIES
    `!k:num->A->bool raw limit l e w.
    lh_history_inv k raw limit l e w ==> lh_quotient_entries k w e`;
  lh_check "LH_USUAL_EXISTS" LH_USUAL_EXISTS
    `!k:num->A->bool w:lh_symbol->A list->A e n t ns. lh_usual_shape e n t ns
    ==> ?v. lh_usual_witness k w e n t ns v`;
  lh_check "LH_USUAL_SHAPES" LH_USUAL_SHAPES
    `!k:num->A->bool raw limit xs e w n t ns v u.
    lh_history_inv k raw limit xs e w /\ lh_usual_witness k w e n t ns v
    ==> v IN lh_el k (lh_eval k w (lh_from_list ns) u t)`;
  lh_check "LH_USUAL_TEST" LH_USUAL_TEST
    `!k:num->A->bool raw limit xs e w a. lh_history_inv k raw limit xs e w
    ==> lh_test_subset k lh_usual_key (lh_usual_provide k e w a) w e a`;
  lh_check "LH_INV_AT_END" LH_INV_AT_END
    `!k:num->A->bool raw cap l.
    oc_sizes k /\ lh_program lh_catalog cap [] l /\
    lh_ax k raw (lh_concrete_handler k) [] (lh_initial k) l
    ==> lh_history_inv k raw cap l (lh_record_run [] l)
          (lh_prefix_table k raw (lh_concrete_handler k) l)`;
  lh_check "LH_USUAL_INSTANCES" LH_USUAL_INSTANCES
    `!k:num->A->bool base cap l.
    let h = lh_concrete_handler k and raw = lh_usual_raw k base l in
    oc_sizes k /\ lh_program lh_catalog cap [] l
    ==> (lh_ax k raw h [] (lh_initial k) l <=>
         !xs a ys. let e = lh_record_run [] xs and w = lh_prefix_table k raw h xs in
           l = APPEND xs (CONS a ys) ==>
             lh_test_subset k (\e a z. ~lh_usual_key e a z) base w e a)`;
  lh_check "LH_NO_EXTRA_TESTS" LH_NO_EXTRA_TESTS
    `!k:num->A->bool base cap l.
    oc_sizes k /\ lh_program lh_catalog cap [] l /\ lh_only_usual l
    ==> lh_ax k (lh_usual_raw k base l) (lh_concrete_handler k) [] (lh_initial k) l`;
  lh_check "LH_USUAL_PROGRAM" LH_USUAL_PROGRAM
    `!k:num->A->bool cap l.
    let h = lh_concrete_handler k and raw = lh_usual_raw k (\z. lh_bot k) l in
    let e = lh_record_run [] l and w = lh_prefix_table k raw h l in
    oc_sizes k /\ lh_program lh_catalog cap [] l /\ lh_only_usual l
    ==> lh_history_inv k raw cap l e w /\ lh_live k e w /\
        (!m r b g x y t. lh_derives e m r b (lh_eq g x y t) ==> lh_holds k w r g x y t) /\
        (!xs ys. l = APPEND xs ys ==>
          let u = lh_prefix_table k raw h xs in
          lh_history_inv k raw cap xs (lh_record_run [] xs) u /\
          lh_agrees (lh_vocab (lh_record_run [] xs)) u w)`;
  lh_check "LH_MODEL_SEPARATION" LH_MODEL_SEPARATION
    `!k:num->A->bool. oc_sizes k ==> lh_separation_laws k`;
  lh_check "LH_CHECKED_QUOTIENT" LH_CHECKED_QUOTIENT
    `!k:num->A->bool raw limit xs e w u c i a r s.
    let q = lh_app k (u (lh_global c [i]) []) a in
    lh_history_inv k raw limit xs e w /\ lh_agrees (lh_vocab e) w u /\
    MEM (lh_roleof lh_r_quot c) e /\ MEM (lh_checked c [i]) e /\
    0 < i /\ a IN lh_class k i /\ r IN lh_el k (lh_reltype k a) /\ s IN lh_el k (lh_reltype k a)
    ==> (lh_app k q r = lh_app k q s <=> r = s) /\
        (~(r = s) ==> DISJOINT (lh_el k (lh_app k q r)) (lh_el k (lh_app k q s)))`;
  lh_check "LH_HISTORY_COROLLARIES" LH_HISTORY_COROLLARIES
    `!k:num->A->bool raw limit xs e w.
    lh_history_inv k raw limit xs e w ==> lh_interpretation k e w`;
  lh_check "LH_CHECKED_INTERPRETATION" LH_CHECKED_INTERPRETATION
    `!k:num->A->bool cap l base.
    let raw = lh_usual_raw k base l and h = lh_concrete_handler k in
    let e = lh_record_run [] l and w = lh_prefix_table k raw h l in
    oc_sizes k /\ lh_program lh_catalog cap [] l /\ (lh_only_usual l \/ lh_other_tests k base l)
    ==> lh_interpretation k e w /\ lh_history_inv k raw cap l e w /\
        (!xs ys. l = APPEND xs ys ==>
          let u = lh_prefix_table k raw h xs and old = lh_record_run [] xs in
          lh_interpretation k old u /\ lh_history_inv k raw cap xs old u /\
          lh_agrees (lh_vocab old) u w)`;
  lh_check "LH_ADMITTED_INTERPRETATION" LH_ADMITTED_INTERPRETATION
    `!k:num->A->bool. oc_sizes k
    ==> !ds r cap e. lh_admitted lh_catalog r cap ds e
    ==> ?l. lh_archive lh_catalog r cap [] ds l /\ lh_program lh_catalog cap [] l /\
        e = lh_record_run [] l /\
        !base. let raw = lh_usual_raw k base l and h = lh_concrete_handler k in
        let w = lh_prefix_table k raw h l in
        lh_only_usual l \/ lh_other_tests k base l
    ==> lh_interpretation k e w /\ lh_history_inv k raw cap l e w /\
        (!xs ys. l = APPEND xs ys ==>
          let u = lh_prefix_table k raw h xs and old = lh_record_run [] xs in
          lh_interpretation k old u /\ lh_history_inv k raw cap xs old u /\
          lh_agrees (lh_vocab old) u w)`;;
