(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_TWO_PACK; LH_TWO_PUBLIC; LH_TWO_OUT;
     LH_TWO_TX; LH_TWO_PREFIX; LH_TWO_FAMILIES;
     LH_TWO_EXPANSION; LH_TWO_POSITIVE; LH_ALIGN_IDENTICAL;
     LH_TWO_PACK_OK; LH_TWO_INSTALL; LH_TWO_ADMITTED;
     LH_TWO_ISSUED] in
  if List.length results <> 13 || List.length (List.sort_uniq compare results) <> 13
  then failwith "stage 14 admission inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 admission result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_TWO_PREFIX" LH_TWO_PREFIX
    `!r. let e = lh_permit r (lh_headers 0 [lh_two_family]) in
    lh_prefix e 0 r 3 (lh_derives e 0 r 3) lh_two_fields 0 []
      [lh_var 1;lh_var 0] (lh_sort_tm (lh_succ lh_zero))`;
  lh_check "LH_TWO_FAMILIES" LH_TWO_FAMILIES
    `!r. lh_check_families [] 0 r 3 [lh_two_family] [] (lh_succ lh_zero)`;
  lh_check "LH_TWO_EXPANSION" LH_TWO_EXPANSION
    `!r. lh_expansion [] 0 r 3 [lh_two_family] [] (lh_succ lh_zero)
                       [] [] [lh_two_family] lh_two_views`;
  lh_check "LH_TWO_POSITIVE" LH_TWO_POSITIVE
    `!r. lh_positive [] (lh_permit r (lh_headers 0 [lh_two_family]))
    0 r 3 [lh_two_family] [] (lh_succ lh_zero) lh_two_views`;
  lh_check "LH_ALIGN_IDENTICAL" LH_ALIGN_IDENTICAL
    `!r cap p g a xs.
     lh_align r cap p g (CONS (lh_assume a) xs) (CONS (lh_assume a) xs) <=>
     lh_form r cap p g a /\ lh_align r cap p (lh_ext g a) xs xs`;
  lh_check "LH_TWO_PACK_OK" LH_TWO_PACK_OK
    `!r. lh_pack_ok
     (APPEND lh_two_public (lh_grants r (APPEND (lh_headers 0 [lh_two_family])
                                                 (lh_con_sigs 0 [lh_two_family]))))
     (lh_permit r (lh_headers 0 [lh_two_family])) 0 r 3 [] (lh_succ lh_zero)
     [lh_two_family] lh_two_views lh_two_pack`;
  lh_check "LH_TWO_INSTALL" LH_TWO_INSTALL
    `!r. lh_install [] 0 r 3 [lh_two_family] [] [] [lh_two_family]
                  lh_two_views [lh_two_pack] lh_two_out`;
  lh_check "LH_TWO_ADMITTED" LH_TWO_ADMITTED
    `!r. lh_admitted lh_catalog r 3 [(lh_two_tx,[])] (lh_permit r lh_two_out)`;
  lh_check "LH_TWO_ISSUED" LH_TWO_ISSUED
    `!r. let e = lh_permit r lh_two_out in
    MEM (lh_group 0 (lh_succ lh_zero) lh_two_views [2]
           [lh_row_body [] lh_two_views [2] 0]) e /\
    MEM (lh_sig 2 0 (lh_peer_type [] lh_two_views (lh_succ lh_zero) 0)) e /\
    MEM (lh_checked 2 []) e`;;
