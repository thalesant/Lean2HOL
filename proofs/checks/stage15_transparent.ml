(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_TRANSPARENT_HISTORY; LH_TRANSPARENT_ENV; LH_TRANSPARENT_TYPE;
     LH_TRANSPARENT_NULLARY; LH_TRANSPARENT_VARIABLE; LH_TRANSPARENT_ADMIT;
     LH_TRANSPARENT_CHECKS; LH_TRANSPARENT_FIELD] in
  if List.length results <> 8 || List.length (List.sort_uniq compare results) <> 8
  then failwith "stage 15 transparent inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 15 transparent result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_TRANSPARENT_TYPE" LH_TRANSPARENT_TYPE
    `!e m r cap g c a u.
    MEM (lh_sig c 0 (lh_sort_tm u)) e /\ MEM (lh_checked c []) e /\
    MEM (lh_delta c 0 a) e /\ lh_inst (lh_actuals []) a = a /\
    lh_lsub (lh_actuals []) u = u /\ lh_scoped m g a /\ lh_lscope m u /\
    lh_derives e m r cap (lh_ctx g)
    ==> lh_derives e m r cap (lh_eq g (lh_const_tm c []) a (lh_sort_tm u))`;
  lh_check "LH_TRANSPARENT_NULLARY" LH_TRANSPARENT_NULLARY
    `!e m r cap g c f u.
    MEM (lh_sig c 0 (lh_sort_tm u)) e /\ MEM (lh_checked c []) e /\
    MEM (lh_delta c 0 (lh_const_tm f [])) e /\
    lh_lsub (lh_actuals []) u = u /\ lh_lscope m u /\
    lh_derives e m r cap (lh_ctx g)
    ==> lh_derives e m r cap
          (lh_eq g (lh_const_tm c []) (lh_const_tm f []) (lh_sort_tm u))`;
  lh_check "LH_TRANSPARENT_VARIABLE" LH_TRANSPARENT_VARIABLE
    `!e m r cap g c a u i.
    MEM (lh_sig c 0 (lh_sort_tm u)) e /\ MEM (lh_checked c []) e /\
    MEM (lh_delta c 0 a) e /\ lh_inst (lh_actuals []) a = a /\
    lh_lsub (lh_actuals []) u = u /\ lh_scoped m g a /\ lh_lscope m u /\
    lh_leval r u <= cap /\ lh_derives e m r cap (lh_ctx g) /\
    lh_local g i (lh_assume (lh_const_tm c []))
    ==> lh_has (lh_derives e m r cap) g (lh_var i) a`;
  lh_check "LH_TRANSPARENT_ADMIT" LH_TRANSPARENT_ADMIT
    `!s. lh_wr_validations lh_catalog 2 [] (lh_transparent_history s) /\
       lh_wr_run [] (MAP lh_wr_node (lh_transparent_history s)) = lh_transparent_env`;
  lh_check "LH_TRANSPARENT_CHECKS" LH_TRANSPARENT_CHECKS
    `!r. let p = lh_derives lh_transparent_env 1 r 2 in
       let ps = [lh_assume (lh_sort_tm lh_zero)] and qs = [lh_assume (lh_const_tm 7 [])] in
       ~(ps = qs) /\ lh_align r 2 p [] ps qs /\
       lh_has p ps (lh_var 0) (lh_sort_tm lh_zero) /\
       lh_has p qs (lh_var 0) (lh_sort_tm lh_zero)`;
  lh_check "LH_TRANSPARENT_FIELD" LH_TRANSPARENT_FIELD
    `!r. let e = lh_wr_run [] (MAP lh_wr_node (lh_transparent_history r)) in
       let ps = [lh_assume (lh_sort_tm lh_zero)] and qs = [lh_assume (lh_const_tm 7 [])] in
       lh_wr_validations lh_catalog 2 [] (lh_transparent_history r) /\
       ~(ps = qs) /\ lh_align r 2 (lh_derives e 1 r 2) [] ps qs /\
       lh_wr_fields e 1 r ps [] [lh_assume (lh_var 0)] /\
       lh_wr_fields e 1 r qs [] [lh_assume (lh_var 0)]`;;
