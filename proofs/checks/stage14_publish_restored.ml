(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_EXPORT_ISSUE; LH_BLOCK_EXPORT; LH_RESTORED_EXPORTS;
     LH_PUBLISH_RESTORED; LH_RESTORED_ROWS] in
  if List.length results <> 5 || List.length (List.sort_uniq compare results) <> 5
  then failwith "stage 14 publish_restored inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 publish_restored result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_EXPORT_ISSUE" LH_EXPORT_ISSUE
    `!limit e a j.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    lh_export (lh_record_out e a) j /\ ~lh_export e j
    ==> ?s c n t. lh_backs e a s /\ MEM (lh_sig c n t) (FST (SND a)) /\
          (j = lh_value_req c (list_of_seq s n) t \/
           ?p b. MEM (lh_delta c p b) (FST (SND a)) /\
                 j = lh_delta_req c (list_of_seq s n) t b)`;
  lh_check "LH_BLOCK_EXPORT" LH_BLOCK_EXPORT
    `!limit e a m fs ks hits wide vs packs j.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_export (lh_record_out e a) j /\ ~lh_export e j
    ==> ?s. lh_backs e a s /\
       (lh_export (APPEND e (lh_permit s (lh_skeleton m fs vs))) j \/
        ?n l peers tys rows i. MEM (lh_peers n l peers tys rows) packs /\ i < LENGTH vs /\
          j = lh_value_req (EL i peers) (list_of_seq s n)
            (lh_close (FST (EL i tys)) (SND (EL i tys))))`;
  lh_check "LH_RESTORED_EXPORTS" LH_RESTORED_EXPORTS
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs history limit.
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    let env = lh_record_out e a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\ lh_block_restored k w e a m fs ks hits wide vs
    ==> !j r. lh_export env j /\ ~lh_export e j ==> lh_meets k pub r j`;
  lh_check "LH_PUBLISH_RESTORED" LH_PUBLISH_RESTORED
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs history limit.
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    let env = lh_record_out e a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\ lh_block_restored k w e a m fs ks hits wide vs
    ==> lh_extension_data k e w env pub /\ lh_live k env pub /\
        lh_indexed env /\ lh_same_keys e env /\ lh_ctor_data k pub env /\ lh_prior_uses k pub env /\
        (!caller m' r cap. lh_agrees (lh_vocab env) pub caller ==>
           lh_installed_nodes k caller env env m' r cap /\
           lh_installed_peers k caller env m' r cap)`;
  lh_check "LH_RESTORED_ROWS" LH_RESTORED_ROWS
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows history limit.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    MEM (lh_peers n l peers tys rows) packs /\
    lh_block_restored k w e a m fs ks hits wide vs
    ==> ?q roots bundles.
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f) /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w b (\j. lh_star k) ps xs d /\ lh_index_domain k w b d wide z ==>
       lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z)
    /\
    (!j. j < LENGTH (lh_rows vs) ==>
      let t = lh_row_body (lh_formals n) vs peers j in
      lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs j))) t /\
      lh_uscope n t /\ lh_reads (lh_vocab (lh_record_out e a)) (lh_from_list (list_of_seq r n)) t) /\
    !xs ls. let start = \j. lh_star k in
        LENGTH xs = LENGTH ps /\
        lh_walk_fields k y r start (lh_shared ps vs l) (APPEND xs ls) (lh_row_values start (APPEND xs ls))
        ==> let d = lh_row_values start xs in
            let exp = APPEND e (lh_permit b (lh_headers m wide)) in
            let pick = lh_pick_row e exp m b cap wide ps h vs and ev = lh_eval k w b in
            let slots = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
            let node = lh_compiled_node k w e m b cap wide ps h vs d in
            let sys = lh_compact_rules k ev d (lh_row_range vs) slots (lh_row_index vs) result node in
            let D = lh_index_domain k w b d wide in
            let goal = \w. lh_el k (lh_motive_code k ls (FST w) (SND w)) in
            let act = lh_run_method k ev d slots (\z. EL (LENGTH vs + z) ls) in
            let ans = lh_common_answer k w e m b cap wide ps h vs in
            lh_methods sys goal act /\ lh_compatible sys goal act /\
            lh_solves sys goal act (ans xs ls) /\
            (!q x. D q /\ x IN lh_fiber sys q ==>
              lh_peer_call_at k pub r peers (lh_formals n) (APPEND xs ls) q x = ans xs ls (q,x)) /\
            (!s f. lh_applicable sys (s,f) ==>
              let z = lh_row_number k s and ys = lh_stored k ev d slots s f F in
              let ss = lh_row_shapes vs z and E = lh_eval k pub r (lh_row_values d (APPEND ls ys)) in
              let q = FST (lh_out sys (s,f)) and x = SND (lh_out sys (s,f)) in
              z IN lh_row_range vs /\ LENGTH ss = LENGTH ys /\ D q /\ x IN lh_fiber sys q /\
              lh_written_at k tab b d wide vs q z ys /\
              lh_stored k ev d slots s (ans xs ls o lh_input_at sys (s,f)) T =
                MAP (\j. E (lh_recur_call (lh_formals n) vs peers (LENGTH ss) j (EL j ss))) (lh_children ss) /\
              lh_peer_call_at k pub r peers (lh_formals n) (APPEND xs ls) q x =
                E (lh_row_body (lh_formals n) vs peers z))`;;
