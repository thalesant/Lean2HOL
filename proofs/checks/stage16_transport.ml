(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_ZA_TABLE_FACTS; LH_ZA_REGISTRATIONS; LH_ZA_ID_CODE;
     LH_ZA_COUNTS; LH_COORDINATE_TRANSPORT; LH_CODE_TRANSPORT;
     LH_NATIVE_TRANSPORT; LH_ZA_FROM_TABLE] in
  if List.length results <> 8 || List.length (List.sort_uniq compare results) <> 8
  then failwith "stage 16 transport inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 16 transport result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ZA_TABLE_FACTS" LH_ZA_TABLE_FACTS
    `!k:num->A->bool raw. oc_sizes k ==>
    let w = lh_wr_table k raw lh_za_history in
    lh_ctor_data k w lh_za_env /\ lh_has_arithmetic k w lh_za_env /\
    ?b. lh_program lh_catalog b [] (MAP lh_wr_record lh_za_history)`;
  lh_check "LH_ZA_REGISTRATIONS" LH_ZA_REGISTRATIONS
    `lh_present lh_za_env lh_nat_roles /\ lh_present lh_za_env [lh_r_add] /\
   lh_present lh_za_env [lh_r_identity;lh_r_refl] /\
   MEM (lh_checked 4 [1]) lh_za_env`;
  lh_check "LH_ZA_ID_CODE" LH_ZA_ID_CODE
    `!k:num->A->bool raw. oc_sizes k ==>
    let w = lh_wr_table k raw lh_za_history in
    !a x y. a IN lh_class k 1 /\ x IN lh_el k a /\ y IN lh_el k a ==>
       lh_app k (lh_app k (lh_app k (w (lh_global 4 [1]) []) a) x) y =
          lh_prp k (x = y)`;
  lh_check "LH_ZA_COUNTS" LH_ZA_COUNTS
    `!k:num->A->bool raw. oc_sizes k ==>
    let w = lh_wr_table k raw lh_za_history in
    let a = w (lh_global 0 []) [] in
    ?en. a IN lh_class k 1 /\ lh_coords (lh_el k a) en /\
         w (lh_global 1 []) [] = en 0 /\
         !m n. lh_app k (lh_app k (w (lh_global 7 []) []) (en m)) (en n) = en (m + n)`;
  lh_check "LH_COORDINATE_TRANSPORT" LH_COORDINATE_TRANSPORT
    `!d:A->bool en:num->A. lh_coords d en ==>
      !op f i. (!m n. f (en m) (en n) = en (op m n)) ==>
        ((!x. x IN d ==> f (en i) x = x) <=> (!n. op i n = n))`;
  lh_check "LH_CODE_TRANSPORT" LH_CODE_TRANSPORT
    `!k:num->A->bool a (en:num->A) eqv f op i.
    oc_sizes k /\ lh_coords (lh_el k a) en /\
    (!x y. x IN lh_el k a /\ y IN lh_el k a ==> eqv x y = lh_prp k (x = y)) /\
    (!m n. f (en m) (en n) = en (op m n))
    ==> (lh_code_holds k (lh_pi k a (\x. eqv (f (en i) x) x)) <=>
         !n. op i n = n)`;
  lh_check "LH_NATIVE_TRANSPORT" LH_NATIVE_TRANSPORT
    `!k:num->A->bool raw r d. oc_sizes k ==>
     (lh_code_holds k (lh_eval k (lh_wr_table k raw lh_za_history) r d lh_za_prop)
      <=> !n:num. 0 + n = n)`;
  lh_check "LH_ZA_FROM_TABLE" LH_ZA_FROM_TABLE
    `!k:num->A->bool w. oc_sizes k /\ lh_interpretation k (lh_wr_run [] lh_za_history) w
    ==> !r d. lh_code_holds k (lh_eval k w r d lh_za_prop)`;;
