(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PEER_CALL_AT; LH_LEGAL_PEER_CALLS; LH_RECUR_PORT;
     LH_RECUR_POSITION; LH_RECUR_FIELD; LH_RECUR_VECTOR;
     LH_ROW_RECURSION; LH_METHOD_PACK_RECURSION; LH_PUBLISHED_CALLS;
     LH_COMPACT_CALLS; LH_COMPACT_RECURSION; LH_WRITTEN_LENGTH;
     LH_COMPACT_ROW_ACTION; LH_COMPACT_ROWS; LH_PUBLISHED_ROWS] in
  if List.length results <> 15 || List.length (List.sort_uniq compare results) <> 15
  then failwith "stage 14 published_rows inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 published_rows result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_RECUR_PORT" LH_RECUR_PORT
    `!k:num->A->bool w r d slots x n z i es ts ys a y rho peers us prefix l p bs js.
    let v = lh_eval k w r in
    oc_sizes k /\ lh_branch_at k d slots x n z i es ts /\ n < LENGTH ys /\
    lh_bounded k v l z es /\
    lh_parallel k w r z (MAP lh_assume es) y rho p bs
      (\u. MAP (v u) ts) (\u. MAP (lh_eval k y rho u) js) /\
    (!t. t IN lh_ports k v d slots 0 x ==>
       a t = lh_peer_call_at k y rho peers us prefix (lh_port_target k v d slots 0 x t)
               (lh_child_at k slots 0 ys t))
    ==> !zs. lh_walk_fields k y rho p bs zs (lh_row_values p zs) ==>
          (a o lh_pair k (lh_nat k n)) (lh_tuple k zs) =
          lh_peer_call_at k y rho peers us prefix (i,MAP (lh_eval k y rho (lh_row_values p zs)) js)
            (lh_run_args k (EL n ys) zs)`;
  lh_check "LH_RECUR_POSITION" LH_RECUR_POSITION
    `!k:num->A->bool w r d slots x n z es ts ys a y rho peers us l base pars ls s vs.
    let v = lh_eval k w r and q = lh_row_values base pars in
    let p = lh_before_field q ys n in
    oc_sizes k /\ lh_branch_at k d slots x n z (lh_target s) es ts /\ n < LENGTH ys /\
    lh_bounded k v l z es /\ lh_pcount vs = LENGTH pars /\ lh_width vs = LENGTH ls /\
    lh_parallel k w r z (MAP lh_assume es) y rho p (lh_inputs s)
      (\u. MAP (v u) ts) (\u. MAP (lh_eval k y rho u) (lh_child_args s)) /\
    (!t. t IN lh_ports k v d slots 0 x ==>
       a t = lh_peer_call_at k y rho peers us (APPEND pars ls) (lh_port_target k v d slots 0 x t)
               (lh_child_at k slots 0 ys t))
    ==> lh_eval k y rho (lh_row_values q (APPEND ls ys))
          (lh_recur_call us vs peers (LENGTH ys) n s) =
        lh_curry_inputs k v z es (a o lh_pair k (lh_nat k n))`;
  lh_check "LH_RECUR_FIELD" LH_RECUR_FIELD
    `!zs k:num->A->bool w y e m r cap fs rho ps h g c u own js ss slots rs d ys endd
         x n z i es ts ls a peers us base pars vs.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let v = lh_eval k w r in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders g /\ lh_fits k w r g d /\ lh_fits k w r c (d o u) /\
    lh_walk_fields k w r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
      fs ps h g c u own js zs ss slots rs /\
    lh_match_given k slots x ys /\ lh_branch_at k (d o u) slots x n z i es ts /\
    d = lh_row_values base pars /\ lh_pcount vs = LENGTH pars /\ lh_width vs = LENGTH ls /\
    (!t. t IN lh_ports k v (d o u) slots 0 x ==>
       a t = lh_peer_call_at k y rho peers us (APPEND pars ls)
               (lh_port_target k v (d o u) slots 0 x t) (lh_child_at k slots 0 ys t))
    ==> lh_eval k y rho (lh_row_values d (APPEND ls ys))
          (lh_recur_call us vs peers (LENGTH ss) n (EL n ss)) =
        lh_curry_inputs k v z es (a o lh_pair k (lh_nat k n))`;
  lh_check "LH_RECUR_VECTOR" LH_RECUR_VECTOR
    `!zs k:num->A->bool w y e m r cap fs rho ps h g c u own js ss slots rs d ys endd
         x ls a peers us base pars vs.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let v = lh_eval k w r in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders g /\ lh_fits k w r g d /\ lh_fits k w r c (d o u) /\
    lh_walk_fields k w r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
      fs ps h g c u own js zs ss slots rs /\
    lh_match_given k slots x ys /\
    d = lh_row_values base pars /\ lh_pcount vs = LENGTH pars /\ lh_width vs = LENGTH ls /\
    (!t. t IN lh_ports k v (d o u) slots 0 x ==>
       a t = lh_peer_call_at k y rho peers us (APPEND pars ls)
               (lh_port_target k v (d o u) slots 0 x t) (lh_child_at k slots 0 ys t))
    ==> lh_assemble k v (d o u) slots 0 x a T =
        MAP (\n. lh_eval k y rho (lh_row_values d (APPEND ls ys))
              (lh_recur_call us vs peers (LENGTH ss) n (EL n ss))) (lh_children ss)`;
  lh_check "LH_ROW_RECURSION" LH_ROW_RECURSION
    `!k:num->A->bool w u y e m r rho cap fs ps h d own js zs ss rs
      cs rows owner result n c z.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) and ev = lh_eval k w r in
    let sys = lh_compact_rules k ev d cs rows owner result n in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) u w /\
    lh_live k exp u /\ lh_realization k u e m r cap /\
    lh_agrees (lh_vocab e) u y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders ps /\ lh_fits k u r ps d /\
    lh_connected k ev d cs rows owner result n c /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
      fs ps h ps ps I own js zs ss (rows z) rs
    ==> !s f ls a peers us base pars vs.
      let ys = lh_stored k ev d rows s f F and t = lh_shape_target k ev d rows s in
      lh_applicable sys (s,f) /\ lh_row_number k s = z /\
      (?endd. lh_walk_fields k u r d zs ys endd) /\
      d = lh_row_values base pars /\ lh_pcount vs = LENGTH pars /\ lh_width vs = LENGTH ls /\
      (!p. p IN lh_shape_ports k ev d rows s ==>
         a p = lh_peer_call_at k y rho peers us (APPEND pars ls) (t p) (f p))
      ==> lh_stored k ev d rows s a T =
        MAP (\n. lh_eval k y rho (lh_row_values d (APPEND ls ys))
              (lh_recur_call us vs peers (LENGTH ss) n (EL n ss))) (lh_children ss)`;
  lh_check "LH_METHOD_PACK_RECURSION" LH_METHOD_PACK_RECURSION
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho.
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
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m
    ==> !z. z IN lh_row_range vs ==>
      let ss = lh_row_shapes vs z in
      !s f ls a peers us base.
      let ys = lh_stored k ev d rows s f F and t = lh_shape_target k ev d rows s in
      lh_applicable sys (s,f) /\ lh_row_number k s = z /\
      d = lh_row_values base xs /\ lh_pcount vs = LENGTH xs /\ lh_width vs = LENGTH ls /\
      (!p. p IN lh_shape_ports k ev d rows s ==>
         a p = lh_peer_call_at k y rho peers us (APPEND xs ls) (t p) (f p))
      ==> lh_stored k ev d rows s a T =
        MAP (\n. lh_eval k y rho (lh_row_values d (APPEND ls ys))
              (lh_recur_call us vs peers (LENGTH ss) n (EL n ss))) (lh_children ss)`;
  lh_check "LH_PUBLISHED_CALLS" LH_PUBLISHED_CALLS
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows q roots bundles history limit.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    MEM (lh_peers n l peers tys rows) packs /\
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f) /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w b (\j. lh_star k) ps xs d /\ lh_index_domain k w b d wide z ==>
       lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z)
    ==> lh_legal_peer_calls k y pub r ps vs l peers (lh_formals n)
          (lh_common_answer k w e m b cap wide ps h vs)`;
  lh_check "LH_COMPACT_CALLS" LH_COMPACT_CALLS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles y rho l limit level xs ls pub peers us.
    let start = \i. lh_star k in
    let d = lh_row_values start xs in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    let ans = lh_common_answer k w e m r cap wide ps h vs in
    lh_legal_peer_calls k y pub rho ps vs level peers us ans /\
    lh_elim (APPEND e (lh_permit rho (lh_headers m wide))) m rho cap wide h level /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    (!xs d z. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k w r d wide z ==>
       lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z) /\
    LENGTH xs = LENGTH ps /\
    lh_walk_fields k y rho start (lh_shared ps vs level) (APPEND xs ls)
      (lh_row_values start (APPEND xs ls))
    ==> !z x. D z /\ x IN lh_fiber sys z ==>
          lh_peer_call_at k pub rho peers us (APPEND xs ls) z x = ans xs ls (z,x)`;
  lh_check "LH_COMPACT_RECURSION" LH_COMPACT_RECURSION
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles y rho l limit level xs ls pub peers us.
    let start = \i. lh_star k in
    let d = lh_row_values start xs in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    let ans = lh_common_answer k w e m r cap wide ps h vs in
    lh_legal_peer_calls k y pub rho ps vs level peers us ans /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v pub /\
    lh_elim (APPEND e (lh_permit rho (lh_headers m wide))) m rho cap wide h level /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    (!xs d z. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k w r d wide z ==>
       lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z) /\
    LENGTH xs = LENGTH ps /\
    lh_walk_fields k y rho start (lh_shared ps vs level) (APPEND xs ls)
      (lh_row_values start (APPEND xs ls))
    ==> !s f. lh_applicable sys (s,f) ==>
       let z = lh_row_number k s and ys = lh_stored k ev d rows s f F in
       let ss = lh_row_shapes vs z in
       lh_stored k ev d rows s (ans xs ls o lh_input_at sys (s,f)) T =
        MAP (\n. lh_eval k pub rho (lh_row_values d (APPEND ls ys))
              (lh_recur_call us vs peers (LENGTH ss) n (EL n ss))) (lh_children ss)`;
  lh_check "LH_WRITTEN_LENGTH" LH_WRITTEN_LENGTH
    `!k:num->A->bool u e exp m r cap wide ps h vs d p z ys.
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\
    z IN lh_row_range vs /\ lh_written_at k u r d wide vs p z ys
    ==> LENGTH (lh_row_shapes vs z) = LENGTH ys`;
  lh_check "LH_COMPACT_ROW_ACTION" LH_COMPACT_ROW_ACTION
    `!k:num->A->bool ev d vs rows result node ls goal ans pub rho us peers s f.
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let act = lh_run_method k ev d rows (\z. EL (LENGTH vs + z) ls) in
    let z = lh_row_number k s and ys = lh_stored k ev d rows s f F in
    let ss = lh_row_shapes vs z and E = lh_eval k pub rho (lh_row_values d (APPEND ls ys)) in
    LENGTH ls = lh_width vs /\ z IN lh_row_range vs /\ LENGTH ss = LENGTH ys /\
    lh_solves sys goal act ans /\ lh_applicable sys (s,f) /\
    lh_stored k ev d rows s (ans o lh_input_at sys (s,f)) T =
       MAP (\n. E (lh_recur_call us vs peers (LENGTH ss) n (EL n ss))) (lh_children ss)
    ==> ans (lh_out sys (s,f)) = E (lh_row_body us vs peers z)`;
  lh_check "LH_COMPACT_ROWS" LH_COMPACT_ROWS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles y rho l limit level xs ls pub peers us.
    let start = \i. lh_star k in
    let d = lh_row_values start xs in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    let goal = \w. lh_el k (lh_motive_code k ls (FST w) (SND w)) in
    let act = lh_run_method k ev d rows (\z. EL (LENGTH vs + z) ls) in
    let ans = lh_common_answer k w e m r cap wide ps h vs in
    lh_legal_peer_calls k y pub rho ps vs level peers us ans /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v pub /\
    lh_elim (APPEND e (lh_permit rho (lh_headers m wide))) m rho cap wide h level /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    (!xs d z. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k w r d wide z ==>
       lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z) /\
    LENGTH xs = LENGTH ps /\
    lh_walk_fields k y rho start (lh_shared ps vs level) (APPEND xs ls)
      (lh_row_values start (APPEND xs ls))
    ==> lh_methods sys goal act /\ lh_compatible sys goal act /\
        lh_solves sys goal act (ans xs ls) /\
        (!q x. D q /\ x IN lh_fiber sys q ==>
          lh_peer_call_at k pub rho peers us (APPEND xs ls) q x = ans xs ls (q,x)) /\
        (!s f. lh_applicable sys (s,f) ==>
          let z = lh_row_number k s and ys = lh_stored k ev d rows s f F in
          let ss = lh_row_shapes vs z and E = lh_eval k pub rho (lh_row_values d (APPEND ls ys)) in
          let q = FST (lh_out sys (s,f)) and x = SND (lh_out sys (s,f)) in
          z IN lh_row_range vs /\ LENGTH ss = LENGTH ys /\ D q /\ x IN lh_fiber sys q /\
          lh_written_at k u r d wide vs q z ys /\
          lh_stored k ev d rows s (ans xs ls o lh_input_at sys (s,f)) T =
            MAP (\n. E (lh_recur_call us vs peers (LENGTH ss) n (EL n ss))) (lh_children ss) /\
          lh_peer_call_at k pub rho peers us (APPEND xs ls) q x =
            E (lh_row_body us vs peers z))`;
  lh_check "LH_PUBLISHED_ROWS" LH_PUBLISHED_ROWS
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows q roots bundles history limit.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    MEM (lh_peers n l peers tys rows) packs /\
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f) /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w b (\j. lh_star k) ps xs d /\ lh_index_domain k w b d wide z ==>
       lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z)
    ==> !xs ls. let start = \j. lh_star k in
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
