(* Load only in a live stock session at the locked generic checkpoint.
   The child gets a private copy of the theorem bindings. The parent
   never loads the axiom and waits for the audit to finish. *)
unset_jrh_lexer;;
let lh_size_ok = Unix.WEXITED 0;;
let lh_size_flags = [Unix.O_WRONLY; Unix.O_TRUNC];;
set_jrh_lexer;;

let () =
  let root = Filename.dirname project_root in
  let clean () =
    lh_check_stock ();
    if can get_type_arity "lean_carrier" then failwith "Carrier already present" in
  let inputs () =
    let cmd = "cd " ^ Filename.quote root ^
              " && python3 scripts/check-obligations.py --application-inputs" in
    let ch = Unix.open_process_in cmd in
    let rec read acc =
      match input_line ch with
      | line -> read (line::acc)
      | exception End_of_file -> List.rev acc in
    let lines = read [] in
    if Unix.close_process_in ch <> lh_size_ok || List.length lines <> 4
    then failwith "Stock lock or application inventory mismatch";
    lines in
  if not !use_file_raise_failure then failwith "Use the handoff launcher";
  clean ();
  let before = inputs () in
  let log = Filename.temp_file ~temp_dir:(Filename.concat root ".local")
                 "fixed-" ".log" in
  print_endline ("Application log: " ^ log);
  flush_all ();
  match Unix.fork () with
  | 0 ->
      (try
         let fd = Unix.openfile log lh_size_flags 0o600 in
         Unix.dup2 fd Unix.stdout; Unix.dup2 fd Unix.stderr; Unix.close fd;
         print_endline "LIVE | fork of locked stock session";
         lh_check "LH_UNIFORM_SOUND" LH_UNIFORM_SOUND
           `!k:num->A->bool. oc_sizes k ==>
    (!raw cap l. lh_wr_history lh_catalog cap [] l /\ lh_wr_tests k raw l ==>
       let w = lh_wr_table k raw l in
       lh_interpretation k (lh_wr_run [] l) w /\
       (!xs ys. l = APPEND xs ys ==>
          lh_interpretation k (lh_wr_run [] xs) (lh_wr_table k raw xs) /\
          lh_agrees (lh_vocab (lh_wr_run [] xs)) (lh_wr_table k raw xs) w) /\
       (!m r n g x y a d.
          lh_derives (lh_wr_run [] l) m r n (lh_eq g x y a) /\ lh_fits k w r g d
          ==> lh_eval k w r d x = lh_eval k w r d y /\
              lh_eval k w r d x IN lh_el k (lh_eval k w r d a))) /\
    (!txs m g x y a.
       (!s. lh_fs s ==> ?b. !cap. b <= cap ==> ?l. lh_claim_at txs m s g x y a cap l)
       ==> !r. ?l b. ALL (\d. ALL lh_fs (SND(SND d))) l /\
          (!cap. b <= cap ==> lh_claim_at txs m r g x y a cap l) /\
          (!raw. lh_wr_tests k raw l ==>
             let w = lh_wr_table k raw l in
             lh_interpretation k (lh_wr_run [] l) w /\
             !d. lh_fits k w r g d ==>
                 lh_eval k w r d x = lh_eval k w r d y /\
                 lh_eval k w r d x IN lh_el k (lh_eval k w r d a))) /\
    (!base cap l. lh_wr_history lh_catalog cap [] l /\
        (lh_only_usual (MAP lh_wr_record l) \/ lh_other_tests k base (MAP lh_wr_record l))
        ==> lh_interpretation k (lh_wr_run [] l)
              (lh_wr_table k (lh_usual_raw k base (MAP lh_wr_record l)) l))`;
         lh_check "LH_ZA_NO_POST" LH_ZA_NO_POST
           `!k:num->A->bool raw. lh_wr_tests k raw lh_za_history`;
         lh_check "LH_ZERO_ADD_SOURCE" LH_ZERO_ADD_SOURCE
           `lh_wr_history lh_catalog 4 [] lh_za_history /\
    lh_has (lh_derives (lh_wr_run [] lh_za_history) 0 (\i:num. 0) 4)
       [] lh_za_prop (lh_sort_tm lh_zero) /\
    lh_has (lh_derives (lh_wr_run [] lh_za_history) 0 (\i:num. 0) 4)
       [] lh_za_proof lh_za_prop`;
         lh_check "LH_NATIVE_TRANSPORT" LH_NATIVE_TRANSPORT
           `!k:num->A->bool raw r d. oc_sizes k ==>
     (lh_code_holds k (lh_eval k (lh_wr_table k raw lh_za_history) r d lh_za_prop)
      <=> !n:num. 0 + n = n)`;
         lh_check "LH_ZA_FROM_TABLE" LH_ZA_FROM_TABLE
           `!k:num->A->bool w. oc_sizes k /\ lh_interpretation k (lh_wr_run [] lh_za_history) w
    ==> !r d. lh_code_holds k (lh_eval k w r d lh_za_prop)`;
         loadt (Filename.concat root "proofs/application/size_audit.ml");
         loadt (Filename.concat root "proofs/application/zero_add.ml");
         flush_all ();
         Stdlib.exit 0
       with exn ->
         prerr_endline ("Exception: " ^ Printexc.to_string exn);
         flush_all ();
         Stdlib.exit 1)
  | pid ->
      let _,status = Unix.waitpid [] pid in
      clean ();
      if status <> lh_size_ok then failwith ("Application failed: " ^ log);
      if inputs () <> before then failwith "Sources changed during application";
      let ch = open_out_gen [Open_append; Open_text] 0o600 log in
      List.iter (fun s -> output_string ch (s ^ "\n"))
        ("PARENT | stock axioms and no lean_carrier" :: before);
      close_out ch;
      print_endline "Stock parent intact. Check the application log with --size-log.";;
