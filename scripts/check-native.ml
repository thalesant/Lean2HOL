(* Load only in the isolated child of the stock paper session. *)
let DT_PARITY_NATIVE = MP (ISPEC lean_sizes_witness DT_PARITY) LEAN_SIZES;;
let QT_RELATIONS_NATIVE = MP (ISPEC lean_sizes_witness QT_RELATIONS) LEAN_SIZES;;
let () =
  lh_check "DT_PARITY_NATIVE" DT_PARITY_NATIVE
    `?(a:lean_carrier) (step:lean_carrier->lean_carrier) (bit:lean_carrier->bool).
         !j. bit (ITER j step a) <=> ODD j`;
  lh_check "QT_RELATIONS_NATIVE" QT_RELATIONS_NATIVE
    `?q:(bool->bool->bool)->lean_carrier->bool.
       (!r. ~(q r = {})) /\ (!r s. ~(r = s) ==> DISJOINT (q r) (q s))`;
  if not (length (axioms()) = 4 &&
      forall (fun th -> mem th (axioms())) [ETA_AX;SELECT_AX;INFINITY_AX;LEAN_SIZES_AX])
    then failwith "Unexpected native theory";
  do_list (fun th -> print_thm th; print_newline()) [DT_PARITY_NATIVE;QT_RELATIONS_NATIVE];
  print_endline "PASS native transports | parity and Boolean quotients | 4 axioms";;
