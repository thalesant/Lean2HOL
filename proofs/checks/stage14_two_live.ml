(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_TWO_ROWS; LH_TWO_OUTPUT; LH_TWO_SYSTEM;
     LH_TWO_SHAPE; LH_TWO_ACTION; LH_TWO_PRED;
     LH_TWO_HEADER_VALUE; LH_TWO_SIGNATURES; LH_TWO_EXPORTS;
     LH_TWO_AGREE; LH_TWO_PRIMITIVES; LH_TWO_SINGLE;
     LH_TWO_PREFIXES; LH_TWO_LIST; LH_TWO_PLAIN;
     LH_TWO_RAW; LH_TWO_BUILDS; LH_TWO_CASES;
     LH_TWO_APPLICABLE; LH_TWO_SHAPE_LAWS; LH_TWO_ACTION_AT;
     LH_TWO_METHODS; LH_TWO_SOLUTION; LH_TWO_WALK;
     LH_TWO_SUPPLY; LH_TWO_SITE; LH_TWO_INSTALLED_PEERS;
     LH_TWO_EXTENSION; LH_TWO_RAW_TEST; LH_TWO_LIVE;
     LH_TWO_SOUND] in
  if List.length results <> 31 || List.length (List.sort_uniq compare results) <> 31
  then failwith "stage 14 two_live inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 two_live result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_TWO_HEADER_VALUE" LH_TWO_HEADER_VALUE
    `!k:num->A->bool s. oc_sizes k ==>
    lh_two_root k s IN lh_el k (lh_two_pi k (\a b. lh_sort k (SUC 0)))`;
  lh_check "LH_TWO_SIGNATURES" LH_TWO_SIGNATURES
    `!k:num->A->bool D w r d.
    oc_sizes k /\ lh_two_fibres k D /\ lh_two_values k D w ==>
    lh_eval k w r d (lh_header lh_two_family) =
      lh_two_pi k (\a b. lh_sort k (SUC 0)) /\
    lh_eval k w r d (lh_con_type 0 lh_two_family lh_two_con) =
      lh_two_pi k (\a b. lh_run_args k D [a;b]) /\
    lh_eval k w r d (lh_peer_type [] lh_two_views (lh_succ lh_zero) 0) =
      lh_two_peer_type k D`;
  lh_check "LH_TWO_EXPORTS" LH_TWO_EXPORTS
    `!k:num->A->bool raw s r j.
    oc_sizes k /\ lh_export (lh_permit s lh_two_out) j ==>
      lh_meets k (lh_two_table k raw s) r j`;
  lh_check "LH_TWO_AGREE" LH_TWO_AGREE
    `!k:num->A->bool raw s w.
    lh_agrees (lh_vocab (lh_permit s lh_two_out)) (lh_two_table k raw s) w
    ==> lh_two_values k (lh_two_root k s) w`;
  lh_check "LH_TWO_PRIMITIVES" LH_TWO_PRIMITIVES
    `!k:num->A->bool w s m r cap.
    lh_primitives_ready k w (lh_permit s lh_two_out) m r cap /\
    lh_q_domains k w (lh_permit s lh_two_out) m r cap`;
  lh_check "LH_TWO_SINGLE" LH_TWO_SINGLE
    `!s m r cap f us a c.
    lh_single (lh_permit s lh_two_out) m r cap f us a c ==>
    f = 0 /\ us = [] /\ a = lh_two_family /\ c = lh_two_con`;
  lh_check "LH_TWO_PREFIXES" LH_TWO_PREFIXES
    `!k:num->A->bool w s m r cap d xs t.
    (lh_supplied_prefix k w (lh_permit s lh_two_out) m r cap d 0 [] xs t <=>
     lh_supplied k w r d (lh_inst (lh_actuals []) (lh_header lh_two_family)) xs t) /\
    (lh_supplied_prefix k w (lh_permit s lh_two_out) m r cap d 1 [] xs t <=>
     lh_supplied k w r d (lh_inst (lh_actuals []) (lh_con_type 0 lh_two_family lh_two_con)) xs t) /\
    (lh_supplied_prefix k w (lh_permit s lh_two_out) m r cap d 2 [] xs t <=>
     lh_supplied k w r d (lh_inst (lh_actuals [])
        (lh_peer_type [] lh_two_views (lh_succ lh_zero) 0)) xs t)`;
  lh_check "LH_TWO_LIST" LH_TWO_LIST
    `!l:A list. LENGTH l = SUC(SUC 0) <=> ?x y. l = [x;y]`;
  lh_check "LH_TWO_PLAIN" LH_TWO_PLAIN
    `!k:num->A->bool w s m r cap d i x y t.
    oc_sizes k /\ (i = 0 \/ i = 1) /\
    lh_supplied_prefix k w (lh_permit s lh_two_out) m r cap d i [] [x;y] t
    ==> lh_eval k w r d x IN lh_class k 0 /\ lh_eval k w r d y IN lh_class k 0`;
  lh_check "LH_TWO_RAW" LH_TWO_RAW
    `!k:num->A->bool D a b.
    oc_sizes k /\ lh_two_fibres k D /\ a IN lh_class k 0 /\ b IN lh_class k 0
    ==> ?l. lh_valid k l /\ ALL (lh_valid k) [a;b] /\
            lh_two_node k D a b = lh_node k l [a;b]`;
  lh_check "LH_TWO_BUILDS" LH_TWO_BUILDS
    `!k:num->A->bool D w s m r cap.
    oc_sizes k /\ lh_two_fibres k D /\ lh_two_values k D w
    ==> lh_builds k w (lh_permit s lh_two_out) m r cap`;
  lh_check "LH_TWO_CASES" LH_TWO_CASES
    `!k:num->A->bool D w s m r cap.
    oc_sizes k /\ lh_two_fibres k D /\ lh_two_values k D w
    ==> lh_record_cases k w (lh_permit s lh_two_out) m r cap /\
        lh_projection_table k w (lh_permit s lh_two_out) m r cap`;
  lh_check "LH_TWO_APPLICABLE" LH_TWO_APPLICABLE
    `!k:num->A->bool w r d D s g.
    oc_sizes k ==>
    (lh_applicable (lh_two_system k w r d D) (s,g) <=>
      ?a b. a IN lh_class k 0 /\ b IN lh_class k 0 /\ s = lh_two_shape k a b)`;
  lh_check "LH_TWO_SHAPE_LAWS" LH_TWO_SHAPE_LAWS
    `!k:num->A->bool w r d D a b g.
    let S = lh_two_system k w r d D and s = lh_two_shape k a b in
    oc_sizes k /\ a IN lh_class k 0 /\ b IN lh_class k 0
    ==> lh_applicable S (s,g) /\ lh_row_number k s = 0 /\
        lh_out S (s,g) = ((0,[a;b]),lh_two_node k D a b) /\
        lh_stored k (lh_eval k w r) d lh_two_rows s g F = [a;b] /\
        (!u. lh_stored k (lh_eval k w r) d lh_two_rows s u T = [])`;
  lh_check "LH_TWO_ACTION_AT" LH_TWO_ACTION_AT
    `!k:num->A->bool w r d D f c.
    let S = lh_two_system k w r d D in
    oc_sizes k /\ lh_applicable S c ==>
      ?a b. a IN lh_class k 0 /\ b IN lh_class k 0 /\
            lh_out S c = ((0,[a;b]),lh_two_node k D a b) /\
            (!u. lh_two_action k w r d f c u = lh_run_args k f [a;b])`;
  lh_check "LH_TWO_METHODS" LH_TWO_METHODS
    `!k:num->A->bool w r d D m f.
    let S = lh_two_system k w r d D and act = lh_two_action k w r d f in
    oc_sizes k /\ lh_two_fibres k D /\
    m IN lh_el k (lh_two_mot k D) /\ f IN lh_el k (lh_two_branch k D m)
    ==> lh_methods S (lh_two_pred k m) act /\ lh_compatible S (lh_two_pred k m) act`;
  lh_check "LH_TWO_SOLUTION" LH_TWO_SOLUTION
    `!k:num->A->bool w r d D m f a b z.
    let S = lh_two_system k w r d D and act = lh_two_action k w r d f in
    oc_sizes k /\ lh_two_fibres k D /\
    m IN lh_el k (lh_two_mot k D) /\ f IN lh_el k (lh_two_branch k D m) /\
    a IN lh_class k 0 /\ b IN lh_class k 0 /\ z IN lh_el k (lh_run_args k D [a;b])
    ==> lh_run_args k (lh_two_peer k D) [m;f;a;b;z] =
         lh_answer S (lh_two_pred k m) act ((0,[a;b]),z)`;
  lh_check "LH_TWO_WALK" LH_TWO_WALK
    `!k:num->A->bool w r d s m cap u f x y z t.
    lh_supplied_prefix k w (lh_permit s lh_two_out) m r cap d 2 [] [u;f;x;y;z] t
    ==> ?v. lh_walk_fields k w r d (lh_peer_tel [] lh_two_views (lh_succ lh_zero) 0)
           (MAP (lh_eval k w r d) [u;f;x;y;z]) v`;
  lh_check "LH_TWO_SUPPLY" LH_TWO_SUPPLY
    `!k:num->A->bool D w r d s m cap u f x y z t.
    let E = lh_eval k w r d in
    oc_sizes k /\ lh_two_fibres k D /\ lh_two_values k D w /\
    lh_supplied_prefix k w (lh_permit s lh_two_out) m r cap d 2 [] [u;f;x;y;z] t
    ==> E u IN lh_el k (lh_two_mot k D) /\
        E f IN lh_el k (lh_two_branch k D (E u)) /\
        E x IN lh_class k 0 /\ E y IN lh_class k 0 /\
        E z IN lh_el k (lh_run_args k D [E x;E y])`;
  lh_check "LH_TWO_SITE" LH_TWO_SITE
    `!s m r cap n l vs peers rows i us ps ls js.
    lh_peer_at (lh_permit s lh_two_out) m r cap n l vs peers rows i us ps ls js
    ==> n = 0 /\ l = lh_succ lh_zero /\ vs = lh_two_views /\ peers = [2] /\
        rows = [lh_row_body [] lh_two_views [2] 0] /\ i = 0 /\
        us = [] /\ ps = [] /\ (?u f. ls = [u;f]) /\ (?x y. js = [x;y])`;
  lh_check "LH_TWO_INSTALLED_PEERS" LH_TWO_INSTALLED_PEERS
    `!k:num->A->bool D w s m r cap.
    oc_sizes k /\ lh_two_fibres k D /\ lh_two_values k D w
    ==> lh_installed_peers k w (lh_permit s lh_two_out) m r cap`;
  lh_check "LH_TWO_EXTENSION" LH_TWO_EXTENSION
    `!k:num->A->bool raw s. oc_sizes k ==>
    lh_extension_data k [] (lh_initial k) (lh_permit s lh_two_out) (lh_two_table k raw s)`;
  lh_check "LH_TWO_RAW_TEST" LH_TWO_RAW_TEST
    `!k:num->A->bool raw s.
    lh_raw_test k (lh_initial k) raw (lh_contribution (lh_two_record s))
      (FST (lh_two_record s))`;
  lh_check "LH_TWO_LIVE" LH_TWO_LIVE
    `!k:num->A->bool raw s. oc_sizes k ==>
    lh_prefix_ready k raw (lh_with_roots k (lh_two_next k)) 3 [lh_two_record s] /\
    lh_live k (lh_permit s lh_two_out) (lh_two_table k raw s) /\
    lh_indexed (lh_permit s lh_two_out)`;
  lh_check "LH_TWO_SOUND" LH_TWO_SOUND
    `!k:num->A->bool raw s. oc_sizes k ==>
    !m r b g x y t. lh_derives (lh_permit s lh_two_out) m r b (lh_eq g x y t)
    ==> lh_holds k (lh_two_table k raw s) r g x y t`;;
