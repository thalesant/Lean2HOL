(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_EXPANDED_PARAMETERS; LH_DISTINCT_PARAMETER; LH_PARAMETER_AS_PROP;
     LH_BOTH_SPELLINGS] in
  if List.length results <> 4 || List.length (List.sort_uniq compare results) <> 4
  then failwith "stage 14 parameter_checks inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 parameter_checks result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_EXPANDED_PARAMETERS" LH_EXPANDED_PARAMETERS
    `!e m r cap fs ps h keys hits f vs c qs fields js.
    ~(fs = []) /\ ps = lh_pars (HD fs) /\
    lh_expansion e m r cap fs ps h keys hits [f] vs /\
    lh_check_families e m r cap [f] ps h /\
    lh_ctors f = [lh_con c qs fields js]
    ==> lh_pars f = ps /\
        let p = lh_derives (APPEND e (lh_permit r (lh_headers m [f]))) m r cap in
        lh_align r cap p [] ps qs /\ p (lh_ctx (APPEND qs fields)) /\
        lh_field_size p r cap h qs fields`;
  lh_check "LH_DISTINCT_PARAMETER" LH_DISTINCT_PARAMETER
    `!e r. let u = lh_imax_expr (lh_param 0) lh_zero in
          let ps = [lh_assume (lh_sort_tm lh_zero)] and qs = [lh_assume (lh_sort_tm u)] in
          ~(ps = qs) /\ lh_align r 1 (lh_derives e 1 r 1) [] ps qs`;
  lh_check "LH_PARAMETER_AS_PROP" LH_PARAMETER_AS_PROP
    `!e r u. lh_lscope 1 u /\ lh_lequiv u lh_zero ==>
     lh_has (lh_derives e 1 r 1) [lh_assume (lh_sort_tm u)] (lh_var 0) (lh_sort_tm lh_zero)`;
  lh_check "LH_BOTH_SPELLINGS" LH_BOTH_SPELLINGS
    `!e r. let u = lh_imax_expr (lh_param 0) lh_zero in
          let ps = [lh_assume (lh_sort_tm lh_zero)] and qs = [lh_assume (lh_sort_tm u)] in
          ~(ps = qs) /\ lh_align r 1 (lh_derives e 1 r 1) [] ps qs /\
          lh_wr_fields e 1 r ps [] [lh_assume (lh_var 0)] /\
          lh_wr_fields e 1 r qs [] [lh_assume (lh_var 0)]`;;
