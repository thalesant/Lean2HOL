(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_WR_STEP; LH_WR_ITEMS; LH_WR_HISTORY;
     LH_WR_RUN; LH_WR_RECORD; LH_WR_TEST;
     LH_WR_TABLE; LH_WR_TESTS; LH_WR_OUTPUT;
     LH_WR_PREFIX; LH_WR_ISSUED; LH_WR_VECTORS;
     LH_SOURCE_GRANTS; LH_WR_PROGRAM; LH_WR_SPLIT;
     LH_SOURCE_COVERAGE; LH_WR_RAW; LH_WR_POST;
     LH_WR_POST_KEYS; LH_WR_EXACT_TEST; LH_WR_AX;
     LH_WR_POSTULATES; LH_WR_RETAIN; LH_FULL_HISTORY;
     LH_WR_EQUATION; LH_WR_USUAL] in
  if List.length results <> 26 || List.length (List.sort_uniq compare results) <> 26
  then failwith "stage 14 full_history inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 full_history result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_WR_OUTPUT" LH_WR_OUTPUT
    `!a e. lh_contribution (lh_wr_record a) = lh_wr_items a /\
           lh_record_out e (lh_wr_record a) = APPEND e (lh_wr_items a)`;
  lh_check "LH_WR_PREFIX" LH_WR_PREFIX
    `!l e. lh_record_run e (MAP lh_wr_record l) = lh_wr_run e l`;
  lh_check "LH_WR_ISSUED" LH_WR_ISSUED
    `!a x. MEM x (lh_concat_map I (SND (SND (lh_wr_record a)))) <=>
    ?s c n t. MEM s (SND (SND a)) /\ MEM (lh_sig c n t) (FST (SND a)) /\
              x = lh_checked c (list_of_seq s n)`;
  lh_check "LH_WR_VECTORS" LH_WR_VECTORS
    `!ss catalog cap e tx items.
    ALL (\s. lh_submitted_tx catalog e s cap tx (APPEND e items)) ss
    ==> lh_wr_event (\top. ALL
        (\gs. ?s. lh_payload catalog top e (lh_canonical_tx tx) items s gs)
        (MAP (\s. lh_grants s items) ss))`;
  lh_check "LH_SOURCE_GRANTS" LH_SOURCE_GRANTS
    `!a catalog cap e. lh_wr_step catalog cap e a ==>
    lh_wr_event (\top. lh_step_check catalog top e (lh_wr_record a)) /\
    lh_record_out e (lh_wr_record a) = APPEND e (lh_wr_items a) /\
    (!x. MEM x (lh_concat_map I (SND (SND (lh_wr_record a)))) <=>
       ?s c n t. MEM s (SND (SND a)) /\ MEM (lh_sig c n t) (FST (SND a)) /\
                 x = lh_checked c (list_of_seq s n))`;
  lh_check "LH_WR_PROGRAM" LH_WR_PROGRAM
    `!l catalog cap e. lh_wr_history catalog cap e l ==>
      lh_wr_event (\top. lh_program catalog top e (MAP lh_wr_record l))`;
  lh_check "LH_WR_SPLIT" LH_WR_SPLIT
    `!xs ys catalog cap e. lh_wr_history catalog cap e (APPEND xs ys) <=>
    lh_wr_history catalog cap e xs /\ lh_wr_history catalog cap (lh_wr_run e xs) ys`;
  lh_check "LH_SOURCE_COVERAGE" LH_SOURCE_COVERAGE
    `!l catalog cap e. lh_wr_history catalog cap e l ==>
    (?b. cap <= b /\ !top. b <= top ==> lh_program catalog top e (MAP lh_wr_record l)) /\
    (!xs ys. l = APPEND xs ys ==>
       lh_record_run e (MAP lh_wr_record xs) = lh_wr_run e xs /\
       lh_wr_history catalog cap e xs /\ lh_wr_history catalog cap (lh_wr_run e xs) ys)`;
  lh_check "LH_WR_RAW" LH_WR_RAW
    `!tx k:num->A->bool w raw items. lh_raw_test k w raw items (lh_canonical_tx tx) <=>
                                     lh_raw_test k w raw items tx`;
  lh_check "LH_WR_POST" LH_WR_POST
    `!a k:num->A->bool w raw.
    lh_raw_test k w raw (lh_contribution (lh_wr_record a)) (FST (lh_wr_record a)) <=>
    lh_raw_test k w raw (lh_wr_items a) (FST a)`;
  lh_check "LH_WR_POST_KEYS" LH_WR_POST_KEYS
    `!a catalog cap e c n t. lh_wr_step catalog cap e a /\
    FST a = lh_ordinary c n t lh_postulate
    ==> !ns. MEM (lh_checked c ns) (lh_wr_items a) <=>
              ?s. MEM s (SND (SND a)) /\ ns = list_of_seq s n`;
  lh_check "LH_WR_EXACT_TEST" LH_WR_EXACT_TEST
    `!a catalog cap e k:num->A->bool w raw.
    lh_wr_step catalog cap e a ==>
    (lh_raw_test k w raw (lh_contribution (lh_wr_record a)) (FST (lh_wr_record a)) <=>
     lh_wr_test k w raw a)`;
  lh_check "LH_WR_AX" LH_WR_AX
    `!l k:num->A->bool raw handler e w catalog cap.
    lh_wr_history catalog cap e l ==>
    (lh_ax k raw handler e w (MAP lh_wr_record l) <=>
     !xs a ys. l = APPEND xs (CONS a ys) ==>
       lh_wr_test k (lh_build k raw handler e w (MAP lh_wr_record xs)) raw a)`;
  lh_check "LH_WR_POSTULATES" LH_WR_POSTULATES
    `!k:num->A->bool raw cap l. lh_wr_history lh_catalog cap [] l ==>
    (lh_ax k raw (lh_concrete_handler k) [] (lh_initial k) (MAP lh_wr_record l) <=>
     lh_wr_tests k raw l)`;
  lh_check "LH_WR_RETAIN" LH_WR_RETAIN
    `!k:num->A->bool raw top l.
    oc_sizes k /\ lh_program lh_catalog top [] (MAP lh_wr_record l) /\
    lh_ax k raw (lh_concrete_handler k) [] (lh_initial k) (MAP lh_wr_record l)
    ==> !xs ys. l = APPEND xs ys ==>
        lh_history_inv k raw top (MAP lh_wr_record xs) (lh_wr_run [] xs) (lh_wr_table k raw xs) /\
        lh_interpretation k (lh_wr_run [] xs) (lh_wr_table k raw xs) /\
        lh_agrees (lh_vocab (lh_wr_run [] xs)) (lh_wr_table k raw xs) (lh_wr_table k raw l)`;
  lh_check "LH_FULL_HISTORY" LH_FULL_HISTORY
    `!k:num->A->bool raw cap l.
    oc_sizes k /\ lh_wr_history lh_catalog cap [] l /\ lh_wr_tests k raw l
    ==> lh_interpretation k (lh_wr_run [] l) (lh_wr_table k raw l) /\
        (?b. cap <= b /\ !top. b <= top ==>
          !xs ys. l = APPEND xs ys ==>
            lh_history_inv k raw top (MAP lh_wr_record xs) (lh_wr_run [] xs) (lh_wr_table k raw xs) /\
            lh_interpretation k (lh_wr_run [] xs) (lh_wr_table k raw xs) /\
            lh_agrees (lh_vocab (lh_wr_run [] xs)) (lh_wr_table k raw xs) (lh_wr_table k raw l))`;
  lh_check "LH_WR_EQUATION" LH_WR_EQUATION
    `!k:num->A->bool raw cap l m r g x y a d.
    let w = lh_wr_table k raw l in
    oc_sizes k /\ lh_wr_history lh_catalog cap [] l /\ lh_wr_tests k raw l /\
    lh_derives (lh_wr_run [] l) m r cap (lh_eq g x y a) /\ lh_fits k w r g d
    ==> lh_eval k w r d x = lh_eval k w r d y /\
        lh_eval k w r d x IN lh_el k (lh_eval k w r d a)`;
  lh_check "LH_WR_USUAL" LH_WR_USUAL
    `!k:num->A->bool base cap l.
    let records = MAP lh_wr_record l in
    let raw = lh_usual_raw k base records in
    oc_sizes k /\ lh_wr_history lh_catalog cap [] l /\
       (lh_only_usual records \/ lh_other_tests k base records)
    ==> lh_interpretation k (lh_wr_run [] l) (lh_wr_table k raw l)`;;
