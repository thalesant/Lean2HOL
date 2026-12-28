(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_CLAIM_AT; LH_CLAIM_RAISE; LH_CLAIM_FINITE;
     LH_POLY_CLAIM; LH_GROUND_SOUND; LH_POLYMORPHIC_SOUND;
     LH_UNIFORM_SOUND] in
  if List.length results <> 7 || List.length (List.sort_uniq compare results) <> 7
  then failwith "stage 15 uniform inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 15 uniform result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_CLAIM_RAISE" LH_CLAIM_RAISE
    `!txs m r g x y a cap l. lh_claim_at txs m r g x y a cap l ==>
      !top. cap <= top ==> lh_claim_at txs m r g x y a top l`;
  lh_check "LH_CLAIM_FINITE" LH_CLAIM_FINITE
    `!txs m r g x y a cap l. lh_claim_at txs m r g x y a cap l ==>
    ALL (\b. ALL lh_fs (SND(SND b))) (MAP lh_fs_record l) /\
    lh_claim_at txs m r g x y a cap (MAP lh_fs_record l) /\
    lh_wr_run [] (MAP lh_fs_record l) = lh_wr_run [] l /\
    !k:num->A->bool raw.
      lh_wr_table k raw (MAP lh_fs_record l) = lh_wr_table k raw l /\
      (lh_wr_tests k raw (MAP lh_fs_record l) <=> lh_wr_tests k raw l)`;
  lh_check "LH_POLY_CLAIM" LH_POLY_CLAIM
    `!txs m g x y a.
    (!s. lh_fs s ==> ?b. !cap. b <= cap ==> ?l. lh_claim_at txs m s g x y a cap l)
    <=> !r. ?l b. ALL (\d. ALL lh_fs (SND(SND d))) l /\
                  !cap. b <= cap ==> lh_claim_at txs m r g x y a cap l`;
  lh_check "LH_GROUND_SOUND" LH_GROUND_SOUND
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
              lh_eval k w r d x IN lh_el k (lh_eval k w r d a)))`;
  lh_check "LH_POLYMORPHIC_SOUND" LH_POLYMORPHIC_SOUND
    `!k:num->A->bool. oc_sizes k ==>
    (!txs m g x y a.
       (!s. lh_fs s ==> ?b. !cap. b <= cap ==> ?l. lh_claim_at txs m s g x y a cap l)
       ==> !r. ?l b. ALL (\d. ALL lh_fs (SND(SND d))) l /\
          (!cap. b <= cap ==> lh_claim_at txs m r g x y a cap l) /\
          (!raw. lh_wr_tests k raw l ==>
             let w = lh_wr_table k raw l in
             lh_interpretation k (lh_wr_run [] l) w /\
             !d. lh_fits k w r g d ==>
                 lh_eval k w r d x = lh_eval k w r d y /\
                 lh_eval k w r d x IN lh_el k (lh_eval k w r d a)))`;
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
              (lh_wr_table k (lh_usual_raw k base (MAP lh_wr_record l)) l))`;;
