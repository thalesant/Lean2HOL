(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_REBASE_ASSEMBLE; LH_ACTUAL_MATCH; LH_PORT_DATA;
     LH_ROW_SECTIONS; LH_PACK_SECTIONS] in
  if List.length results <> 5 || List.length (List.sort_uniq compare results) <> 5
  then failwith "stage 14 pack_sections inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 pack_sections result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_REBASE_ASSEMBLE" LH_REBASE_ASSEMBLE
    `!slots s r k:num->A->bool w v.
    lh_agrees s w v /\ ALL (lh_slot_reads s r) slots ==>
    !d j x f flag. lh_assemble k (lh_eval k w r) d slots j x f flag =
                  lh_assemble k (lh_eval k v r) d slots j x f flag`;
  lh_check "LH_ACTUAL_MATCH" LH_ACTUAL_MATCH
    `!slots k:num->A->bool v d j x b ys.
    lh_actual_fields k v d slots j x b ys ==> lh_match_given k slots x ys`;
  lh_check "LH_PORT_DATA" LH_PORT_DATA
    `!k:num->A->bool w r d cs rows owner result n c s f vocab u.
    let v = lh_eval k w r and ev = lh_eval k u r in
    let slots = rows (lh_row_number k s) and x = SND (lh_unpair k s) in
    let sys = lh_compact_rules k v d cs rows owner result n in
    let ys = lh_stored k v d rows s f F and t = lh_shape_target k v d rows s in
    oc_sizes k /\ lh_connected k v d cs rows owner result n c /\
    lh_applicable sys (s,f) /\ ALL (lh_slot_reads vocab r) slots /\ lh_agrees vocab u w
    ==> lh_wired k ev d slots 0 x (c o t) /\ lh_match_given k slots x ys /\
        (!p. p IN lh_ports k ev d slots 0 x ==>
             lh_child_at k slots 0 ys p = f p /\ p IN lh_shape_ports k v d rows s /\
             lh_port_target k ev d slots 0 x p = t p /\ f p IN lh_fiber sys (t p)) /\
        (!a. lh_assemble k ev d slots 0 x a T = lh_stored k v d rows s a T)`;
  lh_check "LH_ROW_SECTIONS" LH_ROW_SECTIONS
    `!k:num->A->bool w u y e m r rho cap fs ps h d own js zs ss rs
      cs rows owner result n c z j.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) and ev = lh_eval k w r in
    let sys = lh_compact_rules k ev d cs rows owner result n and ts = lh_children ss in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) u w /\
    lh_live k exp u /\ lh_realization k u e m r cap /\
    lh_agrees (lh_vocab e) u y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders ps /\ lh_fits k u r ps d /\
    lh_connected k ev d cs rows owner result n c /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
      fs ps h ps ps I own js zs ss (rows z) rs
    ==> ?level. !s f ls.
      let ys = lh_stored k ev d rows s f F and t = lh_shape_target k ev d rows s in
      let q = lh_row_values d (APPEND ls ys) in
      let hyp = \l. lh_ih (LENGTH ls) (LENGTH ss + l) (EL l ts) (EL (EL l ts) ss) in
      lh_applicable sys (s,f) /\ lh_row_number k s = z /\
      (?endd. lh_walk_fields k u r d zs ys endd) /\ LENGTH fs <= LENGTH ls /\
      (!p. p IN lh_shape_ports k ev d rows s ==>
        lh_motive_code k ls (t p) (f p) IN lh_class k j)
      ==> (!l ih. l < LENGTH ts /\ LENGTH ih = l ==>
            lh_eval k y rho (lh_row_values q ih) (hyp l) IN lh_class k (level l)) /\
          (!a. (!p. p IN lh_shape_ports k ev d rows s ==>
                  a p IN lh_el k (lh_motive_code k ls (t p) (f p))) ==>
             let hs = lh_stored k ev d rows s a T in
             LENGTH hs = LENGTH ts /\
             lh_walk_fields k y rho q
               (list_of_seq (\l. lh_assume (hyp l)) (LENGTH ts))
               hs (lh_row_values q hs))`;
  lh_check "LH_PACK_SECTIONS" LH_PACK_SECTIONS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho j.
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
      let ts = lh_children ss in
      ?level. !s f ls.
      let ys = lh_stored k ev d rows s f F and t = lh_shape_target k ev d rows s in
      let q = lh_row_values d (APPEND ls ys) in
      let hyp = \l. lh_ih (LENGTH ls) (LENGTH ss + l) (EL l ts) (EL (EL l ts) ss) in
      lh_applicable sys (s,f) /\ lh_row_number k s = z /\
      LENGTH vs <= LENGTH ls /\
      (!p. p IN lh_shape_ports k ev d rows s ==>
        lh_motive_code k ls (t p) (f p) IN lh_class k j)
      ==> (!l ih. l < LENGTH ts /\ LENGTH ih = l ==>
            lh_eval k y rho (lh_row_values q ih) (hyp l) IN lh_class k (level l)) /\
          (!a. (!p. p IN lh_shape_ports k ev d rows s ==>
                  a p IN lh_el k (lh_motive_code k ls (t p) (f p))) ==>
             let hs = lh_stored k ev d rows s a T in
             LENGTH hs = LENGTH ts /\
             lh_walk_fields k y rho q
               (list_of_seq (\l. lh_assume (hyp l)) (LENGTH ts))
               hs (lh_row_values q hs))`;;
