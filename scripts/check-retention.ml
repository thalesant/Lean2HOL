(* Compatibility checks for the review names after proofs/replay.ml.
   The proofs and the closed statement checks live in the two_roots checkpoint. *)
let review_read_label = LH_READ_HEADER_LABEL;;
let review_loaded = LH_RESTORED_LOADED;;
let review_run = LH_INVARIANT_PREFIX;;

let () =
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then failwith "Open retention result")
    [review_read_label; review_loaded; review_run];
  lh_check_stock ();
  print_endline "PASS retention review | 3 checks | 3 stock axioms";;
