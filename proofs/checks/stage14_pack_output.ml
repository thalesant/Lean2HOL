(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_SPINE_ARGUMENT_SCOPE; LH_COPY_LEVELS; LH_PACK_FIXED;
     LH_SPECIAL_MEANING; LH_PACK_FEED; LH_KEPT_MEANING;
     LH_COPY_SPEC; LH_PACK_COPY; LH_PACK_COPIED_MEANING;
     LH_PACK_ORIGINAL_MEANING; LH_PACK_ROW; LH_PACK_METHOD_TARGET;
     LH_MEANING_STACK; LH_PACK_WRITTEN; LH_PACK_OUTPUT] in
  if List.length results <> 15 || List.length (List.sort_uniq compare results) <> 15
  then failwith "stage 14 pack_output inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 pack_output result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_SPINE_ARGUMENT_SCOPE" LH_SPINE_ARGUMENT_SCOPE
    `!xs e m r cap g a b t.
    lh_spine r cap (lh_derives e m r cap) g t a xs b
    ==> ALL (lh_scoped m g) xs`;
  lh_check "LH_COPY_LEVELS" LH_COPY_LEVELS
    `!sigs m b cap ps us args f r.
    lh_k52 sigs m b cap ps us args f /\ list_of_seq r m = list_of_seq b m
    ==> MAP (lh_leval r) us = MAP (lh_leval b) us /\
        ALL (lh_scoped m ps) args`;
  lh_check "LH_PACK_FIXED" LH_PACK_FIXED
    `!k:num->A->bool u y sigs m b cap ps us args f r d.
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) u y /\
    lh_k52 sigs m b cap ps us args f /\ list_of_seq r m = list_of_seq b m
    ==> MAP (lh_leval r) us = MAP (lh_leval b) us /\
        MAP (lh_eval k y r d) args = MAP (lh_eval k u b d) args /\
        MAP (lh_eval k y r d) args = MAP (lh_eval k y b d) args`;
  lh_check "LH_SPECIAL_MEANING" LH_SPECIAL_MEANING
    `!k:num->A->bool y r d ps us args a.
    lh_binders (lh_fields a) ==>
    lh_ctor_meaning k y r d (lh_special_ctor ps us args a) =
    lh_ctor_meaning k y (lh_leval r o lh_actuals us)
      (lh_eval k y r d o lh_feed lh_var args) a`;
  lh_check "LH_PACK_FEED" LH_PACK_FEED
    `!f:lh_term->A g args.
    MAP f args = MAP g args ==> !i. i < LENGTH args ==>
      (f o lh_feed lh_var args) i = (g o lh_feed lh_var args) i`;
  lh_check "LH_KEPT_MEANING" LH_KEPT_MEANING
    `!k:num->A->bool u y sigs f j r d b x us.
    lh_keeps_ctor k u sigs f j /\ lh_agrees (lh_vocab sigs) u y /\
    MEM (lh_checked (lh_cname (EL j (lh_ctors f))) (MAP (lh_leval b) us)) sigs /\
    MAP (lh_leval r) us = MAP (lh_leval b) us /\
    (!i. i < LENGTH (lh_pars f) ==> d i = x i)
    ==> lh_ctor_meaning k y (lh_leval r o lh_actuals us) d (EL j (lh_ctors f)) =
        lh_ctor_meaning k u (lh_leval b o lh_actuals us) x (EL j (lh_ctors f))`;
  lh_check "LH_COPY_SPEC" LH_COPY_SPEC
    `!e m b cap fs ps h ks hits wide vs i.
    lh_expansion e m b cap fs ps h ks hits wide vs /\
    LENGTH fs <= i /\ i < LENGTH vs
    ==> let a = EL i vs in
        lh_spec a = lh_special ps (lh_levels a) (lh_fixed_args a) (lh_owner a)`;
  lh_check "LH_PACK_COPY" LH_PACK_COPY
    `!k:num->A->bool w u y l limit sigs m b cap ps h gs us args f j d r.
    let e = lh_record_run [] l in
    let a = EL j (lh_ctors f) in
    lh_program lh_catalog limit [] l /\ lh_indexed e /\ lh_live k e w /\
    lh_ctor_data k w e /\ lh_same_keys e sigs /\ lh_vocab e SUBSET lh_vocab sigs /\
    lh_agrees (lh_vocab e) w u /\ lh_agrees (lh_vocab sigs) u y /\
    lh_live k sigs u /\ list_of_seq r m = list_of_seq b m /\
    lh_copy_guards e sigs m b cap ps h (lh_nested gs us args) /\
    MEM f gs /\ j < LENGTH (lh_ctors f)
    ==> MAP (lh_leval r) us = MAP (lh_leval b) us /\
        MAP (lh_eval k y r d) args = MAP (lh_eval k y b d) args /\
        lh_ctor_meaning k y r d (lh_special_ctor ps us args a) =
        lh_ctor_meaning k u (lh_leval b o lh_actuals us)
          (lh_eval k u b d o lh_feed lh_var args) a`;
  lh_check "LH_PACK_COPIED_MEANING" LH_PACK_COPIED_MEANING
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i j y l limit rho.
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
    list_of_seq rho m = list_of_seq r m /\ i < LENGTH wide /\ LENGTH fs <= i /\
    j < LENGTH (lh_ctors (EL i wide)) /\ j < LENGTH (lh_ctors (lh_owner a))
    ==> MAP (lh_leval rho) (lh_levels a) = MAP (lh_leval r) (lh_levels a) /\
        MAP (lh_eval k y rho d) (lh_fixed_args a) = MAP (lh_eval k y r d) (lh_fixed_args a) /\
        lh_ctor_meaning k y rho d (EL j (lh_ctors (lh_spec a))) =
        lh_ctor_meaning k u r d (EL j (lh_ctors (EL i wide)))`;
  lh_check "LH_PACK_ORIGINAL_MEANING" LH_PACK_ORIGINAL_MEANING
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i j y rho.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let a = EL i vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\
    list_of_seq rho m = list_of_seq r m /\ i < LENGTH fs /\
    j < LENGTH (lh_ctors (EL i wide)) /\ j < LENGTH (lh_ctors (lh_owner a))
    ==> MAP (lh_leval rho) (lh_levels a) = MAP (lh_leval r) (lh_levels a) /\
        MAP (lh_eval k y rho d) (lh_fixed_args a) = MAP (lh_eval k y r d) (lh_fixed_args a) /\
        lh_ctor_meaning k y rho d (EL j (lh_ctors (lh_spec a))) =
        lh_ctor_meaning k u r d (EL j (lh_ctors (EL i wide)))`;
  lh_check "LH_PACK_ROW" LH_PACK_ROW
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
    ==> !z p ys. z IN lh_row_range vs /\ lh_written_at k u r d wide vs p z ys ==>
        let a = EL (lh_row_index vs z) vs in
        MAP (lh_leval rho) (lh_levels a) = MAP (lh_leval r) (lh_levels a) /\
        MAP (lh_eval k y rho d) (lh_fixed_args a) = MAP (lh_eval k y r d) (lh_fixed_args a) /\
        SND (lh_ctor_meaning k y rho d (lh_row_ctor vs z)) (SND p) ys`;
  lh_check "LH_PACK_METHOD_TARGET" LH_PACK_METHOD_TARGET
    `!k:num->A->bool y rho r d vs z ix ys ls ih a.
    let i = lh_row_index vs z and c = lh_row_ctor vs z in
    let v = EL i vs in
    i < LENGTH ls /\
    MAP (lh_leval rho) (lh_levels v) = MAP (lh_leval r) (lh_levels v) /\
    MAP (lh_eval k y rho d) (lh_fixed_args v) = MAP (lh_eval k y r d) (lh_fixed_args v) /\
    SND (lh_ctor_meaning k y rho d c) ix ys /\
    lh_run_args k (lh_eval k y r d
      (lh_call (lh_cname c) (lh_levels v) (lh_fixed_args v))) ys = a
    ==> lh_eval k y rho (lh_row_values d (APPEND (APPEND ls ys) ih))
          (lh_method_result vs z (LENGTH ls) (LENGTH ih)) =
        lh_app k (lh_run_args k (EL i ls) ix) a`;
  lh_check "LH_MEANING_STACK" LH_MEANING_STACK
    `!k:num->A->bool y r d c ix ys.
    SND (lh_ctor_meaning k y r d c) ix ys ==>
    LENGTH ys = LENGTH (lh_fields c) /\
    lh_walk_fields k y r d (lh_fields c) ys (lh_row_values d ys) /\
    MAP (lh_eval k y r (lh_row_values d ys)) (lh_results c) = ix`;
  lh_check "LH_PACK_WRITTEN" LH_PACK_WRITTEN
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
    lh_agrees (lh_vocab sigs) v y /\ lh_root_operations k w v y m r fs ps h /\
    list_of_seq rho m = list_of_seq r m
    ==> !z p ys. z IN lh_row_range vs /\ lh_written_at k u r d wide vs p z ys ==>
        let i = lh_row_index vs z and c = lh_row_ctor vs z in
        let a = lh_make k (lh_leval r h) (lh_public_code k u r d vs p) (lh_row_tag vs z) ys in
        FST p = i /\ i < LENGTH vs /\ LENGTH ys = LENGTH (lh_fields c) /\
        lh_walk_fields k y rho d (lh_fields c) ys (lh_row_values d ys) /\
        MAP (lh_eval k y rho (lh_row_values d ys)) (lh_results c) = SND p /\
        (!ls ih. LENGTH vs <= LENGTH ls ==>
          lh_eval k y rho (lh_row_values d (APPEND (APPEND ls ys) ih))
             (lh_method_result vs z (LENGTH ls) (LENGTH ih)) =
          lh_app k (lh_run_args k (EL i ls) (SND p)) a)`;
  lh_check "LH_PACK_OUTPUT" LH_PACK_OUTPUT
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y l limit rho.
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
    list_of_seq rho m = list_of_seq r m /\
    (!z. D z ==> c z = public z)
    ==> !s f. lh_applicable sys (s,f) ==>
          let z = lh_shape_index k ev d (lh_row_index vs) result s in
          let j = lh_row_number k s and ys = lh_stored k ev d rows s f F in
          let i = lh_row_index vs j and c = lh_row_ctor vs j in
          let a = SND (lh_out sys (s,f)) in
          D z /\ j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys /\
          lh_out sys (s,f) = (z,a) /\ a IN lh_el k (public z) /\
          FST z = i /\ i < LENGTH vs /\ LENGTH ys = LENGTH (lh_fields c) /\
          lh_walk_fields k y rho d (lh_fields c) ys (lh_row_values d ys) /\
          MAP (lh_eval k y rho (lh_row_values d ys)) (lh_results c) = SND z /\
          (!ls ih. LENGTH vs <= LENGTH ls ==>
            lh_eval k y rho (lh_row_values d (APPEND (APPEND ls ys) ih))
              (lh_method_result vs j (LENGTH ls) (LENGTH ih)) =
            lh_app k (lh_run_args k (EL i ls) (SND z)) a)`;;
