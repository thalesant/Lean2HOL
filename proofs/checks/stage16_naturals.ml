(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_ZA_NPACK; LH_ZA_NBASE; LH_ZA_NTX;
     LH_ZA_NOUT; LH_ZA_NODES; LH_ZA_NENV;
     LH_ZA_NFAM; LH_ZA_NEXPAND; LH_ZA_NPOS;
     LH_ZA_NPACK_OK; LH_ZA_NSTEP; LH_ZA_NLIST;
     LH_ZA_NHISTORY] in
  if List.length results <> 13 || List.length (List.sort_uniq compare results) <> 13
  then failwith "stage 16 naturals inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 16 naturals result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ZA_NFAM" LH_ZA_NFAM
    `!r. lh_check_families [] 0 r 4 [lh_nat_family 0 1 2] [] (lh_succ lh_zero)`;
  lh_check "LH_ZA_NEXPAND" LH_ZA_NEXPAND
    `!r. lh_expansion [] 0 r 4 [lh_nat_family 0 1 2] [] (lh_succ lh_zero)
             [] [] [lh_nat_family 0 1 2] [lh_nat_view 0 1 2]`;
  lh_check "LH_ZA_NPOS" LH_ZA_NPOS
    `!r. lh_positive [] (lh_permit r (lh_headers 0 [lh_nat_family 0 1 2]))
    0 r 4 [lh_nat_family 0 1 2] [] (lh_succ lh_zero) [lh_nat_view 0 1 2]`;
  lh_check "LH_ZA_NPACK_OK" LH_ZA_NPACK_OK
    `!r. r = (\i:num. 0) \/ r = (\i:num. 1) ==>
    lh_submitted_pack
      (APPEND lh_za_nbase (lh_grants r (APPEND (lh_headers 0 [lh_nat_family 0 1 2])
                                              (lh_con_sigs 0 [lh_nat_family 0 1 2]))))
      (lh_permit r (lh_headers 0 [lh_nat_family 0 1 2])) 0 r 4 [] (lh_succ lh_zero)
      [lh_nat_family 0 1 2] [lh_nat_view 0 1 2] lh_za_npack`;
  lh_check "LH_ZA_NSTEP" LH_ZA_NSTEP
    `lh_wr_step lh_catalog 4 [] (HD lh_za_nodes)`;
  lh_check "LH_ZA_NLIST" LH_ZA_NLIST
    `lh_wr_items (HD lh_za_nodes) =
    [lh_sig 0 0 (lh_sort_tm (lh_succ lh_zero)); lh_sig 1 0 (lh_const_tm 0 []);
     lh_sig 2 0 (lh_pi_tm (lh_const_tm 0 []) (lh_const_tm 0 []));
     lh_block 0 [lh_nat_family 0 1 2] [];
     lh_sig 3 1 (lh_peer_type [] [lh_nat_view 0 1 2] (lh_param 0) 0);
     lh_group 1 (lh_param 0) [lh_nat_view 0 1 2] [3]
       [lh_row_body [lh_param 0] [lh_nat_view 0 1 2] [3] 0;
        lh_row_body [lh_param 0] [lh_nat_view 0 1 2] [3] 1];
     lh_checked 0 []; lh_checked 1 []; lh_checked 2 []; lh_checked 3 [0];
     lh_checked 0 []; lh_checked 1 []; lh_checked 2 []; lh_checked 3 [1]]`;
  lh_check "LH_ZA_NHISTORY" LH_ZA_NHISTORY
    `lh_wr_history lh_catalog 4 [] lh_za_nodes /\
    lh_za_nenv = APPEND (lh_wr_items (HD lh_za_nodes))
                        (MAP2 lh_roleof lh_nat_roles [0;1;2])`;;
