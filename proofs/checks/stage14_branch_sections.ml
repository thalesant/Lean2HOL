(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_CHILD_CODE; LH_BRANCH_CONTEXT; LH_WITHOUT_HEADERS;
     LH_BRANCH_TERM; LH_BRANCH_INDICES; LH_BRANCH_PARALLEL;
     LH_INPUT_VECTOR; LH_SECTION_SAMPLE; LH_CHILD_SECTION;
     LH_BRANCH_SECTION] in
  if List.length results <> 10 || List.length (List.sort_uniq compare results) <> 10
  then failwith "stage 14 branch_sections inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 branch_sections result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_BRANCH_CONTEXT" LH_BRANCH_CONTEXT
    `!zs k:num->A->bool w e m r cap q fs ps h g c u own js ss slots rs d ys endd
          shape n z i ds ts.
    lh_binders g /\ lh_fits k w r g d /\ lh_walk_fields k w r d zs ys endd /\
    lh_field_trace e m r cap (lh_derives e m r cap) q fs ps h g c u own js zs ss slots rs /\
    lh_match_given k slots shape ys /\
    lh_branch_at k (d o u) slots shape n z i ds ts
    ==> n < LENGTH zs /\ ?g' c' u' f bs is.
         EL n zs = lh_assume f /\ EL n ss = lh_child i bs is /\ lh_binders g' /\
         lh_fits k w r g' (lh_before_field d ys n) /\
         (oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r c (d o u)
          ==> lh_fits k w r c' z) /\
         z = lh_before_field d ys n o u' /\
         lh_input_trace e m r cap (lh_derives e m r cap) q fs ps h g' c' u' f bs i is ds ts`;
  lh_check "LH_WITHOUT_HEADERS" LH_WITHOUT_HEADERS
    `!t e b m fs r.
    lh_reads (lh_vocab (APPEND e (lh_permit b (lh_headers m fs)))) r t /\
    lh_absent (MAP lh_name fs) t ==> lh_reads (lh_vocab e) r t`;
  lh_check "LH_BRANCH_TERM" LH_BRANCH_TERM
    `!k:num->A->bool w y e m r cap fs rho g t a b.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared exp /\ lh_agrees (lh_vocab e) w y /\
    list_of_seq rho m = list_of_seq r m /\ lh_absent (MAP lh_name fs) t /\
    lh_derives exp m r cap (lh_eq g t a b)
    ==> !d. lh_eval k y rho d t = lh_eval k w r d t`;
  lh_check "LH_BRANCH_INDICES" LH_BRANCH_INDICES
    `!es k:num->A->bool w y e m r cap fs rho q g c u xs ys js ts d.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared exp /\ lh_agrees (lh_vocab e) w y /\
    list_of_seq rho m = list_of_seq r m /\ ALL (lh_absent (MAP lh_name fs)) js /\
    lh_arg_trace (lh_derives exp m r cap) q g c u xs ys es js ts
    ==> MAP (lh_eval k y rho d) js = MAP (lh_eval k w r d) js`;
  lh_check "LH_BRANCH_PARALLEL" LH_BRANCH_PARALLEL
    `!bs k:num->A->bool w y e m r cap fs rho q ps h g c u a i js ds ts d.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k exp w /\ lh_agrees (lh_vocab e) w y /\
    list_of_seq rho m = list_of_seq r m /\ lh_fits k w r g d /\
    lh_input_trace exp m r cap (lh_derives exp m r cap) q fs ps h g c u a bs i js ds ts
    ==> lh_parallel k w r (d o u) (MAP lh_assume ds) y rho d bs
          (\z. MAP (lh_eval k w r z) ts) (\z. MAP (lh_eval k y rho z) js)`;
  lh_check "LH_INPUT_VECTOR" LH_INPUT_VECTOR
    `!ds k:num->A->bool w r d b zs p.
    oc_sizes k /\ lh_input_types k (lh_eval k w r) d ds b /\
    lh_walk_fields k w r d (MAP lh_assume ds) zs p
    ==> ALL (lh_valid k) zs /\
        lh_tuple k zs IN lh_samples k (lh_eval k w r) d ds /\
        lh_extend_tuple k d (lh_tuple k zs) = p /\
        (!x. lh_read_inputs k ds x (lh_tuple k zs) = lh_run_args k x zs)`;
  lh_check "LH_SECTION_SAMPLE" LH_SECTION_SAMPLE
    `!k:num->A->bool w r u ds y rho p es ts js b zs z.
    oc_sizes k /\ lh_input_types k (lh_eval k w r) u ds b /\
    lh_parallel k w r u (MAP lh_assume ds) y rho p es
      (\v. MAP (lh_eval k w r v) ts) (\v. MAP (lh_eval k y rho v) js) /\
    lh_walk_fields k y rho p es zs z
    ==> lh_tuple k zs IN lh_samples k (lh_eval k w r) u ds /\
        MAP (lh_eval k w r (lh_extend_tuple k u (lh_tuple k zs))) ts =
          MAP (lh_eval k y rho z) js /\
        (!x. lh_read_inputs k ds x (lh_tuple k zs) = lh_run_args k x zs)`;
  lh_check "LH_CHILD_SECTION" LH_CHILD_SECTION
    `!k:num->A->bool w r u ds ts y rho d ls xs x tail s a.
    let p = lh_row_values d xs in
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    let n = LENGTH xs + LENGTH (CONS x tail) in
    let b = lh_child_code k w r u ds ts (EL (lh_target s) ls) x in
    oc_sizes k /\ lh_target s < LENGTH ls /\
    lh_input_types k (lh_eval k w r) u ds b /\
    (!t. t IN lh_samples k (lh_eval k w r) u ds ==> a t IN lh_el k (b t)) /\
    lh_parallel k w r u (MAP lh_assume ds) y rho p (lh_inputs s)
      (\z. MAP (lh_eval k w r z) ts) (\z. MAP (lh_eval k y rho z) (lh_child_args s))
    ==> let section = lh_curry_inputs k (lh_eval k w r) u ds a in
        section IN lh_el k (lh_eval k y rho q (lh_ih (LENGTH ls) n (LENGTH xs) s)) /\
        (!t. t IN lh_samples k (lh_eval k w r) u ds ==> lh_read_inputs k ds section t = a t)`;
  lh_check "LH_BRANCH_SECTION" LH_BRANCH_SECTION
    `!k:num->A->bool w y e m r cap fs rho ps h g c u f ds ts d ls xs x tail s j a.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let p = lh_row_values d xs in
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    let n = LENGTH xs + LENGTH (CONS x tail) in
    let b = lh_child_code k w r (p o u) ds ts (EL (lh_target s) ls) x in
    let samples = lh_samples k (lh_eval k w r) (p o u) ds in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_fits k w r g p /\ lh_fits k w r c (p o u) /\
    lh_input_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
       fs ps h g c u f (lh_inputs s) (lh_target s) (lh_child_args s) ds ts /\
    lh_target s < LENGTH ls /\
    (!t. t IN samples ==> b t IN lh_class k j) /\
    (!t. t IN samples ==> a t IN lh_el k (b t))
    ==> let section = lh_curry_inputs k (lh_eval k w r) (p o u) ds a in
        section IN lh_el k (lh_eval k y rho q (lh_ih (LENGTH ls) n (LENGTH xs) s)) /\
        (!t. t IN samples ==> lh_read_inputs k ds section t = a t)`;;
