(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_ZA_EQ; LH_ZA_REFL; LH_ZA_SUCC;
     LH_ZA_SUM; LH_ZA_PROP; LH_ZA_MOTIVE;
     LH_ZA_CONGR; LH_ZA_STEP; LH_ZA_PROOF;
     LH_ZA_FORMATION; LH_ZA_BASE; LH_ZA_INDUCTION_STEP;
     LH_ZA_DERIVATION; LH_ZERO_ADD_SOURCE] in
  if List.length results <> 14 || List.length (List.sort_uniq compare results) <> 14
  then failwith "stage 16 source inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 16 source result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ZA_FORMATION" LH_ZA_FORMATION
    `lh_has (lh_derives lh_za_env 0 (\i:num. 0) 4) [] lh_za_prop (lh_sort_tm lh_zero)`;
  lh_check "LH_ZA_BASE" LH_ZA_BASE
    `lh_has (lh_derives lh_za_env 0 (\i:num. 0) 4) [] (lh_za_refl (lh_const_tm 1 []))
     (lh_apply lh_za_motive (lh_const_tm 1 []))`;
  lh_check "LH_ZA_INDUCTION_STEP" LH_ZA_INDUCTION_STEP
    `lh_has (lh_derives lh_za_env 0 (\i:num. 0) 4) [] lh_za_step
     (lh_pi_tm (lh_const_tm 0 [])
       (lh_pi_tm (lh_apply lh_za_motive (lh_var 0))
         (lh_apply lh_za_motive (lh_za_succ (lh_var 1)))))`;
  lh_check "LH_ZA_DERIVATION" LH_ZA_DERIVATION
    `lh_has (lh_derives lh_za_env 0 (\i:num. 0) 4) [] lh_za_proof lh_za_prop`;
  lh_check "LH_ZERO_ADD_SOURCE" LH_ZERO_ADD_SOURCE
    `lh_wr_history lh_catalog 4 [] lh_za_history /\
    lh_has (lh_derives (lh_wr_run [] lh_za_history) 0 (\i:num. 0) 4)
       [] lh_za_prop (lh_sort_tm lh_zero) /\
    lh_has (lh_derives (lh_wr_run [] lh_za_history) 0 (\i:num. 0) 4)
       [] lh_za_proof lh_za_prop`;;
