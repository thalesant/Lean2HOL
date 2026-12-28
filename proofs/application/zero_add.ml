(* Load only in the isolated application process after size_audit.ml.
   The interpreted statement is kept as an independently checked theorem. *)
let LH_ZERO_ADD_HOLDS = prove
 (`!raw r d. let k = @k:num->lean_carrier->bool. oc_sizes k in
    lh_code_holds k (lh_eval k (lh_wr_table k raw lh_za_history) r d lh_za_prop)`,
  GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  let fixed = CONJUNCT1(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_FIXED_SOUND) in
  let admit = CONJUNCT1 LH_ZERO_ADD_SOURCE in
  let raw = `raw:lh_symbol->lean_carrier` in
  let tests = ISPECL [lean_sizes_witness;raw] LH_ZA_NO_POST in
  let model = CONJUNCT1(MP (SPECL [raw;`4`;`lh_za_history`] fixed) (CONJ admit tests)) in
  MATCH_ACCEPT_TAC (MATCH_MP LH_ZA_FROM_TABLE (CONJ LEAN_SIZES model)));;

(* EQ_MP consumes the interpreted theorem in the forward direction.
   Neither an arithmetic tactic nor simplification of the goal is used. *)
let LH_ZERO_ADD_NATIVE = prove
 (`!n:num. 0 + n = n`,
  let star = mk_comb(`lh_star:(num->lean_carrier->bool)->lean_carrier`,lean_sizes_witness) in
  let args = [mk_abs(`s:lh_symbol`,star); `\i:num. 0`; mk_abs(`i:num`,star)] in
  let interpreted = REWRITE_RULE[LET_DEF; LET_END_DEF] (SPECL args LH_ZERO_ADD_HOLDS) in
  let transport = MP (ISPECL (lean_sizes_witness::args) LH_NATIVE_TRANSPORT) LEAN_SIZES in
  ACCEPT_TAC (EQ_MP transport interpreted));;

let () =
  let expected = [ETA_AX; SELECT_AX; INFINITY_AX; LEAN_SIZES_AX] in
  let actual = axioms () in
  if List.length actual <> 4 ||
     not (List.for_all (fun th -> List.mem th actual) expected)
  then failwith "Unexpected final theory axioms";
  let check name th statement =
    if hyp th <> [] || frees (concl th) <> [] || type_vars_in_term (concl th) <> []
    then failwith (name ^ ": open theorem");
    lh_check name th statement in
  check "LH_ZERO_ADD_HOLDS" LH_ZERO_ADD_HOLDS
    `!raw r d. let k = @k:num->lean_carrier->bool. oc_sizes k in
      lh_code_holds k (lh_eval k (lh_wr_table k raw lh_za_history) r d lh_za_prop)`;
  check "LH_ZERO_ADD_NATIVE" LH_ZERO_ADD_NATIVE `!n:num. 0 + n = n`;
  print_thm LH_ZERO_ADD_HOLDS; print_newline ();
  print_thm LH_ZERO_ADD_NATIVE; print_newline ();
  print_endline "COMPILED | LH_ZERO_ADD_HOLDS to LH_ZERO_ADD_NATIVE | 4 axioms";;
