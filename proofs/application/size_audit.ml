(* Separate process only, AFTER the generic replay. This file is never
   loaded by proofs/replay.ml. The size sentence is closed even in types. *)
let () = lh_check_stock ();;
new_type ("lean_carrier",0);;

let LEAN_SIZES_AX = new_axiom
  `?k:num->lean_carrier->bool. oc_sizes k`;;

let LEAN_SIZES = SELECT_RULE LEAN_SIZES_AX;;
let lean_sizes_witness = rand (concl LEAN_SIZES);;

let LEAN_NO_UNIVERSE_SET =
  MP (ISPEC lean_sizes_witness LH_NO_UNIVERSE_SET) LEAN_SIZES;;

let LH_FIXED_SOUND = prove
 (`let k = @k:num->lean_carrier->bool. oc_sizes k in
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
              (lh_wr_table k (lh_usual_raw k base (MAP lh_wr_record l)) l))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MATCH_ACCEPT_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
    (MP (ISPEC lean_sizes_witness LH_UNIFORM_SOUND) LEAN_SIZES)));;

let () =
  let expected = [ETA_AX; SELECT_AX; INFINITY_AX; LEAN_SIZES_AX] in
  let actual = axioms () in
  if List.length actual <> 4 ||
     not (List.for_all (fun th -> List.mem th actual) expected)
  then failwith "Unexpected application theory axioms";
  let check name th statement =
    if frees (concl th) <> [] || type_vars_in_term (concl th) <> []
    then failwith (name ^ ": free variable");
    lh_check name th statement in
  let at_sizes tm =
    vsubst [lean_sizes_witness,`k:num->lean_carrier->bool`] tm in
  check "LEAN_SIZES_AX" LEAN_SIZES_AX
    `?k:num->lean_carrier->bool. oc_sizes k`;
  check "LEAN_SIZES" LEAN_SIZES
    `oc_sizes (@k:num->lean_carrier->bool. oc_sizes k)`;
  check "LEAN_NO_UNIVERSE_SET" LEAN_NO_UNIVERSE_SET
    (at_sizes `(!i. IMAGE (\n. lh_universe (k:num->lean_carrier->bool) (SUC n))
                         (:num) <_c k (SUC i)) /\
                ~(?y. lh_valid k y /\
                      lh_elts k y = IMAGE (\n. lh_universe k (SUC n)) (:num))`);
  check "LH_FIXED_SOUND" LH_FIXED_SOUND
    `let k = @k:num->lean_carrier->bool. oc_sizes k in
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
  List.iter print_thm (rev actual);
  print_newline ();
  print_endline "APPLICATION | ETA_AX SELECT_AX INFINITY_AX LEAN_SIZES_AX | 4 axioms";
  print_endline "SIZE AXIOM | ?k:num->lean_carrier->bool. oc_sizes k";
  print_endline "FIXED | LH_FIXED_SOUND | closed instance of LH_UNIFORM_SOUND";;
