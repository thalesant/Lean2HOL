(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_RAISE_SINGLETON_FIELDS; LH_RAISE_ELIM; LH_RAISE_WR_ELIM;
     LH_RAISE_WR_SIG; LH_RAISE_WR_ROW; LH_RAISE_ANSWER_MATCH;
     LH_RAISE_ROW_CHECK; LH_RAISE_PACK_OK; LH_RAISE_SUBMITTED_PACK;
     LH_RAISE_INSTALL; LH_RAISE_SUBMITTED_INSTALL; LH_RAISE_TRANSACTION;
     LH_RAISE_SUBMITTED_TX; LH_RAISE_STEP_CHECK; LH_RAISE_WR_STEP;
     LH_RAISE_PROGRAM; LH_RAISE_WR_HISTORY; LH_RAISE_WR_VALIDATIONS;
     LH_RAISE_ARCHIVE; LH_PROGRAM_CEILING] in
  if List.length results <> 20 || List.length (List.sort_uniq compare results) <> 20
  then failwith "stage 15 ceiling inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 15 ceiling result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_RAISE_SINGLETON_FIELDS" LH_RAISE_SINGLETON_FIELDS
    `!cap top. cap <= top ==>
    !zs e m r g js.
    lh_singleton_fields e m r cap g js zs
    ==> lh_singleton_fields e m r top g js zs`;
  lh_check "LH_RAISE_ELIM" LH_RAISE_ELIM
    `!cap top. cap <= top ==>
    !exp m r wide h v.
    lh_elim exp m r cap wide h v
    ==> lh_elim exp m r top wide h v`;
  lh_check "LH_RAISE_WR_ELIM" LH_RAISE_WR_ELIM
    `!cap top. cap <= top ==>
    !exp m r wide h v.
    lh_wr_elim exp m r cap wide h v
    ==> lh_wr_elim exp m r top wide h v`;
  lh_check "LH_RAISE_WR_SIG" LH_RAISE_WR_SIG
    `!cap top. cap <= top ==>
    !ps vs v r e m i pair.
    lh_wr_sig ps vs v r cap (lh_derives e m r cap) i pair
    ==> lh_wr_sig ps vs v r top (lh_derives e m r top) i pair`;
  lh_check "LH_RAISE_WR_ROW" LH_RAISE_WR_ROW
    `!cap top. cap <= top ==>
    !e n r ps vs v peers k row.
    lh_wr_row e n r cap ps vs v peers k row
    ==> lh_wr_row e n r top ps vs v peers k row`;
  lh_check "LH_RAISE_ANSWER_MATCH" LH_RAISE_ANSWER_MATCH
    `!cap top. cap <= top ==>
    !r e m g us vs peers ss j x.
    lh_answer_match r cap (lh_derives e m r cap) g us vs peers ss j x
    ==> lh_answer_match r top (lh_derives e m r top) g us vs peers ss j x`;
  lh_check "LH_RAISE_ROW_CHECK" LH_RAISE_ROW_CHECK
    `!cap top. cap <= top ==>
    !e n r ps vs v peers k row.
    lh_row_check e n r cap ps vs v peers k row
    ==> lh_row_check e n r top ps vs v peers k row`;
  lh_check "LH_RAISE_PACK_OK" LH_RAISE_PACK_OK
    `!cap top. cap <= top ==>
    !a e exp m r ps h wide vs.
    lh_pack_ok e exp m r cap ps h wide vs a
    ==> lh_pack_ok e exp m r top ps h wide vs a`;
  lh_check "LH_RAISE_SUBMITTED_PACK" LH_RAISE_SUBMITTED_PACK
    `!cap top. cap <= top ==>
    !a e exp m r ps h wide vs.
    lh_submitted_pack e exp m r cap ps h wide vs a
    ==> lh_submitted_pack e exp m r top ps h wide vs a`;
  lh_check "LH_RAISE_INSTALL" LH_RAISE_INSTALL
    `!cap top. cap <= top ==>
    !e m r fs keys hits wide vs packs out.
    lh_install e m r cap fs keys hits wide vs packs out
    ==> lh_install e m r top fs keys hits wide vs packs out`;
  lh_check "LH_RAISE_SUBMITTED_INSTALL" LH_RAISE_SUBMITTED_INSTALL
    `!cap top. cap <= top ==>
    !e m r fs keys hits wide vs packs out.
    lh_submitted_install e m r cap fs keys hits wide vs packs out
    ==> lh_submitted_install e m r top fs keys hits wide vs packs out`;
  lh_check "LH_RAISE_TRANSACTION" LH_RAISE_TRANSACTION
    `!cap top. cap <= top ==>
    !tx catalog e r out.
    lh_transaction catalog e r cap tx out
    ==> lh_transaction catalog e r top tx out`;
  lh_check "LH_RAISE_SUBMITTED_TX" LH_RAISE_SUBMITTED_TX
    `!cap top. cap <= top ==>
    !tx catalog e r out.
    lh_submitted_tx catalog e r cap tx out
    ==> lh_submitted_tx catalog e r top tx out`;
  lh_check "LH_RAISE_STEP_CHECK" LH_RAISE_STEP_CHECK
    `!cap top. cap <= top ==>
    !catalog e a.
    lh_step_check catalog cap e a
    ==> lh_step_check catalog top e a`;
  lh_check "LH_RAISE_WR_STEP" LH_RAISE_WR_STEP
    `!cap top. cap <= top ==>
    !catalog e a.
    lh_wr_step catalog cap e a
    ==> lh_wr_step catalog top e a`;
  lh_check "LH_RAISE_PROGRAM" LH_RAISE_PROGRAM
    `!cap top. cap <= top ==>
    !l catalog e.
    lh_program catalog cap e l
    ==> lh_program catalog top e l`;
  lh_check "LH_RAISE_WR_HISTORY" LH_RAISE_WR_HISTORY
    `!cap top. cap <= top ==>
    !l catalog e.
    lh_wr_history catalog cap e l
    ==> lh_wr_history catalog top e l`;
  lh_check "LH_RAISE_WR_VALIDATIONS" LH_RAISE_WR_VALIDATIONS
    `!cap top. cap <= top ==>
    !ds catalog e.
    lh_wr_validations catalog cap e ds
    ==> lh_wr_validations catalog top e ds`;
  lh_check "LH_RAISE_ARCHIVE" LH_RAISE_ARCHIVE
    `!cap top. cap <= top ==>
    !ds catalog r e l.
    lh_archive catalog r cap e ds l
    ==> lh_archive catalog r top e ds l`;
  lh_check "LH_PROGRAM_CEILING" LH_PROGRAM_CEILING
    `!cap top. cap <= top ==>
    (!e m r z. lh_derives e m r cap z ==> lh_derives e m r top z) /\
    (!catalog e l. lh_program catalog cap e l ==> lh_program catalog top e l) /\
    (!catalog e l. lh_wr_history catalog cap e l ==> lh_wr_history catalog top e l) /\
    (!catalog e ds. lh_wr_validations catalog cap e ds ==> lh_wr_validations catalog top e ds) /\
    (!catalog r e ds l. lh_archive catalog r cap e ds l ==> lh_archive catalog r top e ds l) /\
    (!catalog r e ds out. lh_history catalog r cap e ds out ==> lh_history catalog r top e ds out)`;;
