(* Resolve the names afresh and compare with the original checked sequents. *)
let () =
  let results = [OC_INSERT; OC_SEGMENTS; OC_COFINAL; OC_BOUND; OC_SHELL;
                 OC_FIRST; OC_DISJOINT; OC_GLUE; OC_COHERENCE; OC_WF;
                 OC_INTRO; OC_PACK; OC_MODEL] in
  check_axioms ();
  if hol_version <> "3.2.0+" then failwith "Wrong HOL Light version";
  if Digest.file coherence_file <> initial_digest then
    failwith "Proof source changed. Start a clean session";
  if List.length results <> 13 || List.exists (fun th -> hyp th <> []) results
  then failwith "Open or missing proof";
  (match !initial_coherence with
   | None -> initial_coherence := Some results
   | Some original ->
       if not (List.for_all2 (fun t u -> aconv (concl t) (concl u)) original results)
       then failwith "A theorem name now has a different statement");
  Printf.printf "READY 13 | HOL Light %s | %s\n%!" hol_version project_root;;
