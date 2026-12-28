(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_KEEPS_CTOR; LH_SITE_HEADER; LH_COMMON_LABEL;
     LH_SITE_UNINDEXED; LH_SITE_BUILDS; LH_RESIDUAL_VALUES;
     LH_SITE_RESIDUAL; LH_SITE_FIBRE; LH_SITE_RECORD_CASES;
     LH_KEPT_CALL; LH_KEPT_NODES; LH_KEPT_SINGLE;
     LH_KEPT_BUILDS; LH_KEPT_CASES; LH_KEPT_LATER] in
  if List.length results <> 15 || List.length (List.sort_uniq compare results) <> 15
  then failwith "stage 14 constructor_uses inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 constructor_uses result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_SITE_HEADER" LH_SITE_HEADER
    `!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js.
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js
    ==> lh_header_ok e m b cap ps h f /\ lh_agrees (lh_vocab e) w y /\
        y (lh_global (lh_name f) (list_of_seq b m)) =
        v (lh_global (lh_name f) (list_of_seq b m))`;
  lh_check "LH_COMMON_LABEL" LH_COMMON_LABEL
    `!k:num->A->bool h f ns xs js cs a j.
    oc_sizes k /\ lh_restored_fibre k h f ns xs js cs a /\ ~(h = 0)
    ==> ?l. lh_valid k l /\ !ys. lh_make k h a j ys = lh_node k l ys`;
  lh_check "LH_SITE_UNINDEXED" LH_SITE_UNINDEXED
    `!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d us xs ys u p.
    let E = lh_eval k y r d in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    list_of_seq b m = MAP (lh_leval r) us /\ lh_indices f = [] /\
    lh_walk_fields k v b (\i. lh_star k) qs (MAP E xs) u /\
    lh_walk_fields k v b u ds ys p
    ==> E (lh_call (lh_name f) us xs) = lh_eval k v b p (lh_result_term m f ds js)`;
  lh_check "LH_SITE_BUILDS" LH_SITE_BUILDS
    `!k:num->A->bool w v y e m b cap fs ps h f c qs ds js r d us xs ys t.
    let E = lh_eval k y r d in
    lh_ctor_site k w v y e m b cap fs ps h f 0 c qs ds js /\
    lh_ctors f = [lh_con c qs ds js] /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ys = LENGTH ds /\
    y (lh_global c (list_of_seq b m)) [] =
      lh_constructor k v m b h f 0 (lh_con c qs ds js) /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)))
      (APPEND xs ys) t
    ==> let a = E (lh_call c us (APPEND xs ys)) in
        let S = lh_el k (E (lh_call (lh_name f) us xs)) in
        (a = lh_star k /\ (lh_indices f = [] ==> !z. z IN S ==> z = lh_star k)) \/
        (?l. lh_valid k l /\ ALL (lh_valid k) (MAP E ys) /\ a = lh_node k l (MAP E ys) /\
             (lh_indices f = [] ==> !z. z IN S ==>
                ?zs. ALL (lh_valid k) zs /\ LENGTH zs = LENGTH ds /\ z = lh_node k l zs))`;
  lh_check "LH_RESIDUAL_VALUES" LH_RESIDUAL_VALUES
    `!es k:num->A->bool w v r b d u us S ds f vs ts xs out.
    let t = lh_close ds (lh_call f vs ts) in
    lh_binders es /\ LENGTH xs = LENGTH es /\
    lh_scope 0 (lh_close es t) /\ lh_uscope (LENGTH us) (lh_close es t) /\
    lh_reads S b (lh_close es t) /\ lh_agrees S v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    lh_supplied k w r d (lh_inst (lh_actuals us) (lh_close es t)) xs out
    ==> ?y. lh_walk_fields k v b u es (MAP (lh_eval k w r d) xs) y /\
            (!ys p. lh_walk_fields k v b y ds ys p ==> lh_telescope_values k w r d out ys)`;
  lh_check "LH_SITE_RESIDUAL" LH_SITE_RESIDUAL
    `!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d us xs t.
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js))) xs t
    ==> ?u. lh_walk_fields k v b (\i. lh_star k) qs (MAP (lh_eval k y r d) xs) u /\
            (!ys p. lh_walk_fields k v b u ds ys p ==> lh_telescope_values k y r d t ys)`;
  lh_check "LH_SITE_FIBRE" LH_SITE_FIBRE
    `!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d us xs ix out u.
    let E = lh_eval k y r d in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ix = LENGTH (lh_indices f) /\
    lh_walk_fields k v b (\i. lh_star k) qs (MAP E xs) u /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_header f)) (APPEND xs ix) out
    ==> lh_restored_fibre k (lh_leval b h) (lh_name f) (list_of_seq b m)
          (MAP E xs) (MAP E ix) (lh_ctor_meanings k v b u f)
          (E (lh_call (lh_name f) us (APPEND xs ix)))`;
  lh_check "LH_SITE_RECORD_CASES" LH_SITE_RECORD_CASES
    `!k:num->A->bool w v y e m b cap fs ps h f c qs ds js r d us xs ix t out z.
    let E = lh_eval k y r d in
    lh_ctor_site k w v y e m b cap fs ps h f 0 c qs ds js /\
    lh_ctors f = [lh_con c qs ds js] /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ix = LENGTH (lh_indices f) /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js))) xs t /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_header f)) (APPEND xs ix) out /\
    z IN lh_el k (E (lh_call (lh_name f) us (APPEND xs ix)))
    ==> ?ys. lh_telescope_values k y r d t ys /\
           ((z = lh_star k /\ lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) = 0) \/
            (?l. lh_valid k l /\ ALL (lh_valid k) ys /\ z = lh_node k l ys))`;
  lh_check "LH_KEPT_CALL" LH_KEPT_CALL
    `!k:num->A->bool y public f j n r l us a.
    ~MEM lh_templates public /\ lh_keeps_ctor k y public f j /\
    lh_decl public n r l (lh_cname (EL j (lh_ctors f))) us a
    ==> ?w v e m b cap fs ps h c qs ds js.
        EL j (lh_ctors f) = lh_con c qs ds js /\
        lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
        LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
        a = lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)) /\
        y (lh_global c (list_of_seq b m)) [] =
          lh_constructor k v m b h f j (lh_con c qs ds js) /\
        (!t. lh_decl public n r l (lh_name f) us t ==>
             t = lh_inst (lh_actuals us) (lh_header f))`;
  lh_check "LH_KEPT_NODES" LH_KEPT_NODES
    `!k:num->A->bool y public m r cap.
    ~MEM lh_templates public /\
    (!f j. lh_listed public f /\ j < LENGTH (lh_ctors f) ==> lh_keeps_ctor k y public f j)
    ==> lh_installed_nodes k y public public m r cap`;
  lh_check "LH_KEPT_SINGLE" LH_KEPT_SINGLE
    `!k:num->A->bool y public f n r l us a i g.
    ~MEM lh_templates public /\
    (!p j. lh_listed public p /\ j < LENGTH (lh_ctors p) ==> lh_keeps_ctor k y public p j) /\
    lh_single public n r l i us f g /\ lh_decl public n r l (lh_cname g) us a
    ==> i = lh_name f /\
        ?w v e m b cap fs ps h c qs ds js.
        g = lh_con c qs ds js /\ lh_ctors f = [lh_con c qs ds js] /\
        lh_ctor_site k w v y e m b cap fs ps h f 0 c qs ds js /\
        LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
        a = lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)) /\
        y (lh_global c (list_of_seq b m)) [] =
          lh_constructor k v m b h f 0 (lh_con c qs ds js) /\
        (!t. lh_decl public n r l (lh_name f) us t ==>
             t = lh_inst (lh_actuals us) (lh_header f))`;
  lh_check "LH_KEPT_BUILDS" LH_KEPT_BUILDS
    `!k:num->A->bool y public m r cap.
    ~MEM lh_templates public /\
    (!f j. lh_listed public f /\ j < LENGTH (lh_ctors f) ==> lh_keeps_ctor k y public f j)
    ==> lh_builds k y public m r cap`;
  lh_check "LH_KEPT_CASES" LH_KEPT_CASES
    `!k:num->A->bool y public m r cap.
    ~MEM lh_templates public /\
    (!f j. lh_listed public f /\ j < LENGTH (lh_ctors f) ==> lh_keeps_ctor k y public f j)
    ==> lh_record_cases k y public m r cap`;
  lh_check "LH_KEPT_LATER" LH_KEPT_LATER
    `!k:num->A->bool y z public out f j.
    lh_keeps_ctor k y public f j /\ lh_same_keys public out /\
    lh_named public (lh_name f) /\ lh_named public (lh_cname (EL j (lh_ctors f))) /\
    lh_vocab public SUBSET lh_vocab out /\ lh_agrees (lh_vocab public) y z
    ==> lh_keeps_ctor k z out f j`;;
