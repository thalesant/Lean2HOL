(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PEER_INSTANCE; LH_PEER_INSTANCES; LH_PEER_JOIN;
     LH_BLOCK_PEER_SIG; LH_ISSUED_PEER; LH_PEER_BACKING;
     LH_PACK_AGREEMENT; LH_RECORD_CALL] in
  if List.length results <> 8 || List.length (List.sort_uniq compare results) <> 8
  then failwith "stage 14 peer_instance inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 peer_instance result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PEER_INSTANCES" LH_PEER_INSTANCES
    `!k:num->A->bool w e m r cap.
    lh_installed_peers (k:num->A->bool) w e m r cap <=>
    !u n l vs peers bodies us ps ls.
    (?i js z t. lh_peer_at e m r cap n l vs peers bodies i us ps ls js /\
        lh_supplied_prefix k w e m r cap u (EL i peers) us (lh_recur_args ps ls js z) t) ==>
    lh_peer_instance k w e m r cap u n l vs peers bodies us ps ls`;
  lh_check "LH_PEER_JOIN" LH_PEER_JOIN
    `!k:num->A->bool y env n g bound z m l vs peers bodies us args ls
    pub rho S ev rows result node.
    let E = lh_eval k y g z and start = \i. lh_star k in
    let d = lh_row_values start (MAP E args) and vec = MAP E ls in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let goal = \p. lh_el k (lh_motive_code k vec (FST p) (SND p)) in
    let act = lh_run_method k ev d rows (\j. EL (LENGTH vs + j) vec) in
    let ans = lh_answer sys goal act in
    LENGTH args = lh_pcount vs /\ LENGTH ls = lh_width vs /\ LENGTH us = m /\
    list_of_seq rho m = MAP (lh_leval g) us /\ lh_agrees S pub y /\
    (!j. j < LENGTH (lh_rows vs) ==>
      let t = lh_row_body (lh_formals m) vs peers j in
      lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs j))) t /\
      lh_uscope m t /\ lh_reads S (lh_from_list (list_of_seq rho m)) t) /\
    lh_methods sys goal act /\ lh_compatible sys goal act /\
    (!i js a t.
      lh_peer_at env n g bound m l vs peers bodies i us args ls js /\
      lh_supplied_prefix k y env n g bound z (EL i peers) us (lh_recur_args args ls js a) t
      ==> E (lh_call (EL i peers) us (lh_recur_args args ls js a)) = ans ((i,MAP E js),E a)) /\
    (!s f. lh_applicable sys (s,f) ==>
       let j = lh_row_number k s and ys = lh_stored k ev d rows s f F in
       let ss = lh_row_shapes vs j and read = lh_eval k pub rho (lh_row_values d (APPEND vec ys)) in
       LENGTH ss = LENGTH ys /\
       lh_stored k ev d rows s (ans o lh_input_at sys (s,f)) T =
         MAP (\i. read (lh_recur_call (lh_formals m) vs peers (LENGTH ss) i (EL i ss)))
           (lh_children ss)) /\
    (!i j tag vs' qs ys js t.
        let a = EL i vs and con = lh_row_ctor vs j in
        lh_row_at vs i j tag /\
        ALL2 lh_lequiv vs' (MAP (lh_lsub (lh_actuals us)) (lh_levels a)) /\
        MAP E qs = MAP E (MAP (lh_open_many args o lh_inst (lh_actuals us)) (lh_fixed_args a)) /\
        LENGTH ys = LENGTH (lh_fields con) /\
        lh_supplied_prefix k y env n g bound z (lh_cname con) vs' (APPEND qs ys) t /\
        MAP E js = MAP E (MAP (lh_open_many (APPEND args ys) o lh_inst (lh_actuals us)) (lh_results con))
        ==> (lh_k_guard vs a con ==>
              E (lh_call (lh_name (lh_owner a)) vs' (APPEND qs js)) IN lh_class k 0) /\
            ?s f. lh_applicable sys (s,f) /\ lh_row_number k s = j /\
                  lh_out sys (s,f) = ((i,MAP E js),E (lh_call (lh_cname con) vs' (APPEND qs ys))) /\
                  lh_stored k ev d rows s f F = MAP E ys)
    ==> lh_peer_instance k y env n g bound z m l vs peers bodies us args ls`;
  lh_check "LH_BLOCK_PEER_SIG" LH_BLOCK_PEER_SIG
    `!e m fs vs packs n l peers tys rows i j t.
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
    MEM (lh_peers n l peers tys rows) packs /\ i < LENGTH peers /\
    MEM (lh_sig (EL i peers) j t) (APPEND e (lh_block_items m fs vs packs))
    ==> j = n /\ t = lh_close (FST (EL i tys)) (SND (EL i tys))`;
  lh_check "LH_ISSUED_PEER" LH_ISSUED_PEER
    `!limit e a m fs ks hits wide vs packs n l peers tys rows i.
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_peers n l peers tys rows) packs /\ i < LENGTH vs
    ==> ~lh_named e (EL i peers) /\
        (!j t. MEM (lh_sig (EL i peers) j t) (lh_record_out e a)
               ==> j = n /\ t = lh_close (FST (EL i tys)) (SND (EL i tys)))`;
  lh_check "LH_PEER_BACKING" LH_PEER_BACKING
    `!k:num->A->bool y limit e a m fs ks hits wide vs packs n l peers tys rows
       bound g cap z us args ls bodies.
    let env = lh_record_out e a in
    lh_prepared e /\ lh_indexed e /\ ~MEM lh_templates env /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_peers n l peers tys rows) packs /\
    (?i js x t. lh_peer_at env bound g cap n l vs peers bodies i us args ls js /\
      lh_supplied_prefix k y env bound g cap z (EL i peers) us (lh_recur_args args ls js x) t)
    ==> ?s. lh_backs e a s /\ list_of_seq s n = MAP (lh_leval g) us`;
  lh_check "LH_PACK_AGREEMENT" LH_PACK_AGREEMENT
    `!e a r m fs ks hits wide vs packs n l peers tys rows pub:lh_symbol->A list->A y.
    let env = lh_record_out e a in
    lh_backs e a r /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_peers n l peers tys rows) packs /\ lh_agrees (lh_vocab env) pub y
    ==> lh_includes e env /\ MEM (lh_block m fs (lh_nonrec fs vs)) env /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_skeleton m fs vs)))) pub y /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) pub y /\
        (!c. MEM c (lh_names fs) ==>
          pub (lh_global c (list_of_seq r m)) = y (lh_global c (list_of_seq r m))) /\
        (!i. i < LENGTH vs ==>
          y (lh_global (EL i peers) (list_of_seq r n)) [] =
          pub (lh_global (EL i peers) (list_of_seq r n)) [])`;
  lh_check "LH_RECORD_CALL" LH_RECORD_CALL
    `!k:num->A->bool limit e a m fs ks hits wide vs packs n l peers tys rows
       r cap y pub caller ans bound g ceil z us args ls bodies.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let env = lh_record_out e a and out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    let E = lh_eval k caller g z and start = \i. lh_star k in
    let prefix = APPEND (MAP E args) (MAP E ls) in
    oc_sizes k /\ lh_step_check lh_catalog limit e a /\ lh_backs e a r /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ MEM (lh_peers n l peers tys rows) packs /\
    lh_live k out y /\ lh_agrees (lh_vocab out) y pub /\ lh_agrees (lh_vocab env) pub caller /\
    lh_pack_ok out (APPEND e (lh_permit r (lh_headers m wide))) m r cap ps h wide vs
      (lh_peers n l peers tys rows) /\
    list_of_seq r n = MAP (lh_leval g) us /\
    lh_legal_peer_calls k y pub r ps vs l peers (lh_formals n) ans
    ==> !i js x t.
        lh_peer_at env bound g ceil n l vs peers bodies i us args ls js /\
        lh_supplied_prefix k caller env bound g ceil z (EL i peers) us (lh_recur_args args ls js x) t
        ==> LENGTH args = LENGTH ps /\ LENGTH args = lh_pcount vs /\ LENGTH ls = lh_width vs /\
            LENGTH us = n /\
            lh_walk_fields k y r start (lh_shared ps vs l) prefix (lh_row_values start prefix) /\
            E (lh_call (EL i peers) us (lh_recur_args args ls js x)) =
              ans (MAP E args) (MAP E ls) ((i,MAP E js),E x)`;;
