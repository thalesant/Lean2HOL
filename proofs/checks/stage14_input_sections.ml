(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_UNIFORM_DOMAIN; LH_TRACE_INPUT_TYPES; LH_SECTION_PRODUCT;
     LH_SECTION_LAMBDA; LH_SECTION_SHIFT; LH_IH_PRODUCT;
     LH_IH_SECTION; LH_RECUR_SECTION] in
  if List.length results <> 8 || List.length (List.sort_uniq compare results) <> 8
  then failwith "stage 14 input_sections inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 input_sections result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_UNIFORM_DOMAIN" LH_UNIFORM_DOMAIN
    `!k:num->A->bool w e m r cap p h g c u a b.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_compact_domain p (lh_derives e m r cap) r cap h g c u a b
    ==> ?i. !d. lh_fits k w r c d ==> lh_eval k w r d b IN lh_class k i`;
  lh_check "LH_TRACE_INPUT_TYPES" LH_TRACE_INPUT_TYPES
    `!bs k:num->A->bool w e exp m r cap p fs ps h g c u a i js ds ts j.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_input_trace exp m r cap p (lh_derives e m r cap) fs ps h g c u a bs i js ds ts
    ==> ?n. !d b. lh_fits k w r c d /\
             (!t. t IN lh_samples k (lh_eval k w r) d ds ==> b t IN lh_class k j)
             ==> lh_input_types k (lh_eval k w r) d ds b /\
                 lh_input_product k (lh_eval k w r) d ds b IN lh_class k n`;
  lh_check "LH_SECTION_PRODUCT" LH_SECTION_PRODUCT
    `!ds k:num->A->bool y rho q es w r d f:(num->A)->B g t b.
    lh_parallel k w r d (MAP lh_assume ds) y rho q es f g /\
    (!zs p. lh_walk_fields k y rho q es zs p ==>
       lh_eval k y rho p t = b (lh_tuple k zs))
    ==> lh_eval k y rho q (lh_close es t) = lh_input_product k (lh_eval k w r) d ds b`;
  lh_check "LH_SECTION_LAMBDA" LH_SECTION_LAMBDA
    `!ds k:num->A->bool y rho q es w r d f:(num->A)->B g t b.
    lh_parallel k w r d (MAP lh_assume ds) y rho q es f g /\
    (!zs p. lh_walk_fields k y rho q es zs p ==>
       lh_eval k y rho p t = b (lh_tuple k zs))
    ==> lh_eval k y rho q (lh_abstract es t) = lh_curry_inputs k (lh_eval k w r) d ds b`;
  lh_check "LH_SECTION_SHIFT" LH_SECTION_SHIFT
    `!ds k:num->A->bool w r d y rho p es f:(num->A)->B g q u.
    lh_parallel k w r d (MAP lh_assume ds) y rho p es f g /\ q o u = p
    ==> lh_parallel k w r d (MAP lh_assume ds) y rho q (lh_tren u es)
          (\z. T) (\z. T)`;
  lh_check "LH_IH_PRODUCT" LH_IH_PRODUCT
    `!k:num->A->bool w r u ds y rho d ls xs x tail s f:(num->A)->B g b.
    let p = lh_row_values d xs in
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    let n = LENGTH xs + LENGTH (CONS x tail) in
    lh_target s < LENGTH ls /\
    lh_parallel k w r u (MAP lh_assume ds) y rho p (lh_inputs s) f g /\
    (!zs. lh_walk_fields k y rho p (lh_inputs s) zs (lh_row_values p zs) ==>
       b (lh_tuple k zs) = lh_app k
         (lh_run_args k (EL (lh_target s) ls)
           (MAP (lh_eval k y rho (lh_row_values p zs)) (lh_child_args s)))
         (lh_run_args k x zs))
    ==> lh_eval k y rho q (lh_ih (LENGTH ls) n (LENGTH xs) s) =
        lh_input_product k (lh_eval k w r) u ds b`;
  lh_check "LH_IH_SECTION" LH_IH_SECTION
    `!k:num->A->bool w r u ds y rho d ls xs x tail s f:(num->A)->B g b a.
    let p = lh_row_values d xs in
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    let n = LENGTH xs + LENGTH (CONS x tail) in
    oc_sizes k /\ lh_input_types k (lh_eval k w r) u ds b /\
    (!t. t IN lh_samples k (lh_eval k w r) u ds ==> a t IN lh_el k (b t)) /\
    lh_target s < LENGTH ls /\
    lh_parallel k w r u (MAP lh_assume ds) y rho p (lh_inputs s) f g /\
    (!zs. lh_walk_fields k y rho p (lh_inputs s) zs (lh_row_values p zs) ==>
       b (lh_tuple k zs) = lh_app k
         (lh_run_args k (EL (lh_target s) ls)
           (MAP (lh_eval k y rho (lh_row_values p zs)) (lh_child_args s)))
         (lh_run_args k x zs))
    ==> let z = lh_curry_inputs k (lh_eval k w r) u ds a in
        z IN lh_el k (lh_eval k y rho q (lh_ih (LENGTH ls) n (LENGTH xs) s)) /\
        (!t. t IN lh_samples k (lh_eval k w r) u ds ==> lh_read_inputs k ds z t = a t)`;
  lh_check "LH_RECUR_SECTION" LH_RECUR_SECTION
    `!k:num->A->bool w r u ds y rho d ps ls xs x tail s f:(num->A)->B g a us vs peers.
    let base = lh_row_values d ps in
    let p = lh_row_values base xs in
    let q = lh_row_values base (APPEND (APPEND ls xs) (CONS x tail)) in
    let n = LENGTH xs + LENGTH (CONS x tail) in
    lh_pcount vs = LENGTH ps /\ lh_width vs = LENGTH ls /\
    lh_parallel k w r u (MAP lh_assume ds) y rho p (lh_inputs s) f g /\
    (!zs. lh_walk_fields k y rho p (lh_inputs s) zs (lh_row_values p zs) ==>
       a (lh_tuple k zs) = lh_app k
         (lh_run_args k (lh_run_args k
          (y (lh_global (EL (lh_target s) peers) (MAP (lh_leval rho) us)) [])
          (APPEND ps ls))
          (MAP (lh_eval k y rho (lh_row_values p zs)) (lh_child_args s)))
         (lh_run_args k x zs))
    ==> lh_eval k y rho q (lh_recur_call us vs peers n (LENGTH xs) s) =
        lh_curry_inputs k (lh_eval k w r) u ds a`;;
