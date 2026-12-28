(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_CODE_HOLDS; LH_CODE_TRUTH; LH_CODE_FORALL;
     LH_CODE_EMPTY; LH_COMPILE_HOLDS; LH_COMPILE_CLOSED;
     LH_COMPILE_WRITTEN] in
  if List.length results <> 7 || List.length (List.sort_uniq compare results) <> 7
  then failwith "stage 16 truth inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 16 truth result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_CODE_TRUTH" LH_CODE_TRUTH
    `!k:num->A->bool. oc_sizes k ==>
     (!p. lh_code_holds k (lh_prp k p) <=> p) /\
     (!c. c IN lh_class k 0 ==> ((?v. v IN lh_el k c) <=> lh_code_holds k c))`;
  lh_check "LH_CODE_FORALL" LH_CODE_FORALL
    `!k:num->A->bool a b. oc_sizes k /\
    (!x. x IN lh_el k a ==> b x IN lh_class k 0)
    ==> (lh_code_holds k (lh_pi k a b) <=>
         !x. x IN lh_el k a ==> lh_code_holds k (b x))`;
  lh_check "LH_CODE_EMPTY" LH_CODE_EMPTY
    `!k:num->A->bool b. oc_sizes k ==> lh_code_holds k (lh_pi k (lh_bot k) b)`;
  lh_check "LH_COMPILE_HOLDS" LH_COMPILE_HOLDS
    `!k:num->A->bool e w m r n g p t.
    oc_sizes k /\ lh_interpretation k e w /\
    lh_has (lh_derives e m r n) g p (lh_sort_tm lh_zero) /\
    lh_has (lh_derives e m r n) g t p
    ==> !d. lh_fits k w r g d ==>
          lh_eval k w r d p IN lh_class k 0 /\
          lh_eval k w r d t IN lh_el k (lh_eval k w r d p) /\
          lh_code_holds k (lh_eval k w r d p)`;
  lh_check "LH_COMPILE_CLOSED" LH_COMPILE_CLOSED
    `!k:num->A->bool e w m r n p t.
    oc_sizes k /\ lh_interpretation k e w /\
    lh_has (lh_derives e m r n) [] p (lh_sort_tm lh_zero) /\
    lh_has (lh_derives e m r n) [] t p
    ==> !d. lh_code_holds k (lh_eval k w r d p)`;
  lh_check "LH_COMPILE_WRITTEN" LH_COMPILE_WRITTEN
    `!k:num->A->bool base l cap m r n g p t.
    let records = MAP lh_wr_record l in
    let w = lh_wr_table k (lh_usual_raw k base records) l in
    oc_sizes k /\ lh_wr_history lh_catalog cap [] l /\
    (lh_only_usual records \/ lh_other_tests k base records) /\
    lh_has (lh_derives (lh_wr_run [] l) m r n) g p (lh_sort_tm lh_zero) /\
    lh_has (lh_derives (lh_wr_run [] l) m r n) g t p
    ==> !d. lh_fits k w r g d ==> lh_code_holds k (lh_eval k w r d p)`;;
