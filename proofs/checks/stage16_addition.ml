(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_ZA_ADD_TY; LH_ZA_ADD_TX; LH_ZA_ADD_ITEMS;
     LH_ZA_HISTORY; LH_ZA_ENV; LH_ZA_ROLES;
     LH_ZA_CATALOG; LH_ZA_ADD_CHECK; LH_ZA_ADD_STEP;
     LH_ZA_JOIN; LH_ZA_ADMITTED; LH_ZA_NAMES;
     LH_ZA_NO_POST] in
  if List.length results <> 13 || List.length (List.sort_uniq compare results) <> 13
  then failwith "stage 16 addition inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 16 addition result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ZA_ROLES" LH_ZA_ROLES
    `lh_present lh_za_ienv lh_nat_roles /\
    lh_id_of lh_za_ienv lh_r_nat = 0 /\ lh_id_of lh_za_ienv lh_r_z = 1 /\
    lh_id_of lh_za_ienv lh_r_s = 2 /\ (!i. ~MEM (lh_roleof lh_r_add i) lh_za_ienv)`;
  lh_check "LH_ZA_CATALOG" LH_ZA_CATALOG
    `lh_catalog lh_za_ienv lh_r_add 7 (lh_add_term lh_za_ienv 3)`;
  lh_check "LH_ZA_ADD_CHECK" LH_ZA_ADD_CHECK
    `lh_ordinary_ok lh_za_ienv (\i:num. 0) 4 7 0 lh_za_add_ty
      (lh_open_def (lh_add_term lh_za_ienv 3))`;
  lh_check "LH_ZA_ADD_STEP" LH_ZA_ADD_STEP
    `lh_wr_step lh_catalog 4 lh_za_ienv (lh_za_add_tx,lh_za_add_items,[(\i:num. 0)])`;
  lh_check "LH_ZA_JOIN" LH_ZA_JOIN
    `!l e m cap catalog.
    (lh_wr_history catalog cap e (APPEND l m) <=>
      lh_wr_history catalog cap e l /\ lh_wr_history catalog cap (lh_wr_run e l) m) /\
    lh_wr_run e (APPEND l m) = lh_wr_run (lh_wr_run e l) m`;
  lh_check "LH_ZA_ADMITTED" LH_ZA_ADMITTED
    `lh_wr_history lh_catalog 4 [] lh_za_history /\
   lh_za_env = APPEND lh_za_ienv (APPEND lh_za_add_items [lh_checked 7 []])`;
  lh_check "LH_ZA_NAMES" LH_ZA_NAMES
    `lh_present lh_za_env (CONS lh_r_add lh_nat_roles) /\
   lh_id_of lh_za_env lh_r_nat = 0 /\ lh_id_of lh_za_env lh_r_z = 1 /\
   lh_id_of lh_za_env lh_r_s = 2 /\ lh_id_of lh_za_env lh_r_identity = 4 /\
   lh_id_of lh_za_env lh_r_refl = 5 /\ lh_id_of lh_za_env lh_r_add = 7`;
  lh_check "LH_ZA_NO_POST" LH_ZA_NO_POST
    `!k:num->A->bool raw. lh_wr_tests k raw lh_za_history`;;
