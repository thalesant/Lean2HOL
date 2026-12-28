(* Load Unix before this file. Specialize the new corollaries in
   an isolated child and recheck the stock parent afterwards. *)
unset_jrh_lexer;;
let paper_flags = [Unix.O_WRONLY; Unix.O_TRUNC];;
let paper_exit = Unix.WEXITED 0;;
set_jrh_lexer;;
let () =
  let clean () =
    lh_check_stock ();
    if can get_type_arity "lean_carrier" then failwith "Carrier already present" in
  if not !use_file_raise_failure then failwith "Use the handoff launcher";
  clean ();
  let root = Filename.dirname project_root in
  let log = Filename.temp_file ~temp_dir:(Filename.concat root ".local")
                 "paper-child-" ".log" in
  print_endline ("Native log: " ^ log); flush_all ();
  match Unix.fork () with
  | 0 ->
      (try
         let fd = Unix.openfile log paper_flags 0o600 in
         Unix.dup2 fd Unix.stdout; Unix.dup2 fd Unix.stderr; Unix.close fd;
         loadt (Filename.concat root "proofs/application/size_audit.ml");
         loadt (Filename.concat root "scripts/check-native.ml");
         flush_all (); Stdlib.exit 0
       with exn ->
         prerr_endline (Printexc.to_string exn); flush_all (); Stdlib.exit 1)
  | pid ->
      let _,status = Unix.waitpid [] pid in
      clean ();
      if status <> paper_exit then failwith "Native paper application failed";
      print_endline "PASS paper parent | 3 stock axioms";;
