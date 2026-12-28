(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_ZA_IPS; LH_ZA_IV; LH_ZA_IPACK;
     LH_ZA_IBASE; LH_ZA_ITX; LH_ZA_IOUT;
     LH_ZA_INODES; LH_ZA_IENV; LH_ZA_IFAM;
     LH_ZA_IEXPAND; LH_ZA_IPOS; LH_ZA_IPACK_OK;
     LH_ZA_ISTEP; LH_ZA_ILIST; LH_ZA_IHISTORY] in
  if List.length results <> 15 || List.length (List.sort_uniq compare results) <> 15
  then failwith "stage 16 identity inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 16 identity result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ZA_IFAM" LH_ZA_IFAM
    `lh_check_families lh_za_nenv 1 (\i:num. 1) 4 [lh_identity_family 4 5] lh_za_ips lh_zero`;
  lh_check "LH_ZA_IEXPAND" LH_ZA_IEXPAND
    `lh_expansion lh_za_nenv 1 (\i:num. 1) 4 [lh_identity_family 4 5] lh_za_ips lh_zero
             [] [] [lh_identity_family 4 5] [lh_za_iv]`;
  lh_check "LH_ZA_IPOS" LH_ZA_IPOS
    `lh_positive lh_za_nenv
    (APPEND lh_za_nenv (lh_permit (\i:num. 1) (lh_headers 1 [lh_identity_family 4 5])))
    1 (\i:num. 1) 4 [lh_identity_family 4 5] lh_za_ips lh_zero [lh_za_iv]`;
  lh_check "LH_ZA_IPACK_OK" LH_ZA_IPACK_OK
    `lh_submitted_pack
      (APPEND (APPEND lh_za_nenv lh_za_ibase)
        (lh_grants (\i:num. 1) (APPEND (lh_headers 1 [lh_identity_family 4 5])
                                       (lh_con_sigs 1 [lh_identity_family 4 5]))))
      (APPEND lh_za_nenv (lh_permit (\i:num. 1) (lh_headers 1 [lh_identity_family 4 5])))
      1 (\i:num. 1) 4 lh_za_ips lh_zero [lh_identity_family 4 5] [lh_za_iv] lh_za_ipack`;
  lh_check "LH_ZA_ISTEP" LH_ZA_ISTEP
    `lh_wr_step lh_catalog 4 lh_za_nenv (HD lh_za_inodes)`;
  lh_check "LH_ZA_ILIST" LH_ZA_ILIST
    `lh_wr_items (HD lh_za_inodes) =
    [lh_sig 4 1 (lh_header (lh_identity_family 4 5));
     lh_sig 5 1 (lh_con_type 1 (lh_identity_family 4 5)
                   (lh_con 5 lh_za_ips [] [lh_var 0]));
     lh_block 1 [lh_identity_family 4 5] [4];
     lh_sig 6 1 (lh_peer_type lh_za_ips [lh_za_iv] lh_zero 0);
     lh_group 1 lh_zero [lh_za_iv] [6] [lh_row_body [lh_param 0] [lh_za_iv] [6] 0];
     lh_checked 4 [1]; lh_checked 5 [1]; lh_checked 6 [1]]`;
  lh_check "LH_ZA_IHISTORY" LH_ZA_IHISTORY
    `lh_wr_history lh_catalog 4 lh_za_nenv lh_za_inodes /\
    lh_za_ienv = APPEND (APPEND lh_za_nenv (lh_wr_items (HD lh_za_inodes)))
                        (MAP2 lh_roleof [lh_r_identity;lh_r_refl] [4;5])`;;
