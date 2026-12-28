(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_VALIDATED_CLAIM; LH_FS_NODE; LH_FS_NODES;
     LH_FINITE_NODES; LH_RAISE_CLAIM_LIST; LH_POLY_VALIDATIONS;
     LH_VALIDATED_MEANINGS; LH_POLY_COMPILE] in
  if List.length results <> 8 || List.length (List.sort_uniq compare results) <> 8
  then failwith "stage 16 claims inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 16 claims result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_FS_NODES" LH_FS_NODES
    `!ds. MAP lh_wr_node (MAP lh_fs_node ds) = MAP lh_fs_record (MAP lh_wr_node ds) /\
        MAP FST (MAP lh_fs_node ds) = MAP FST ds /\
        ALL (\d. lh_fs (FST (SND d)) /\ ALL lh_fs (SND (SND d))) (MAP lh_fs_node ds)`;
  lh_check "LH_FINITE_NODES" LH_FINITE_NODES
    `!ds cap. lh_wr_validations lh_catalog cap [] ds ==>
     let l = MAP lh_wr_node ds and u = MAP lh_wr_node (MAP lh_fs_node ds) in
     lh_wr_validations lh_catalog cap [] (MAP lh_fs_node ds) /\
     MAP lh_wr_record u = MAP lh_wr_record l /\ lh_wr_run [] u = lh_wr_run [] l /\
     !k:num->A->bool raw. lh_wr_table k raw u = lh_wr_table k raw l /\
                        (lh_wr_tests k raw u <=> lh_wr_tests k raw l)`;
  lh_check "LH_RAISE_CLAIM_LIST" LH_RAISE_CLAIM_LIST
    `!test m gs r cap ds.
    lh_validated_claim test m gs r cap ds
    ==> !n. cap <= n ==> lh_validated_claim test m gs r n ds`;
  lh_check "LH_POLY_VALIDATIONS" LH_POLY_VALIDATIONS
    `!test m gs.
    (!s. lh_fs s ==> ?b. !cap. b <= cap ==>
       ?ds. lh_validated_claim test m gs s cap ds)
    <=> !r. ?ds b.
       ALL (\d. lh_fs (FST (SND d)) /\ ALL lh_fs (SND (SND d))) ds /\
       !cap. b <= cap ==> lh_validated_claim test m gs r cap ds`;
  lh_check "LH_VALIDATED_MEANINGS" LH_VALIDATED_MEANINGS
    `!k:num->A->bool test m gs r cap ds raw.
    let l = MAP lh_wr_node ds in
    let e = lh_wr_run [] l and w = lh_wr_table k raw l in
    oc_sizes k /\ lh_validated_claim test m gs r cap ds /\ lh_wr_tests k raw l
    ==> lh_interpretation k e w /\
        (?q. lh_schemes k w e m r cap q /\ ALL (lh_meaning k w r q) gs) /\
        (!xs ys. ds = APPEND xs ys ==>
          let old = lh_wr_run [] (MAP lh_wr_node xs) in
          let u = lh_wr_table k raw (MAP lh_wr_node xs) in
          lh_interpretation k old u /\ lh_agrees (lh_vocab old) u w)`;
  lh_check "LH_POLY_COMPILE" LH_POLY_COMPILE
    `!k:num->A->bool test m g p t.
    let gs = [lh_eq g p p (lh_sort_tm lh_zero); lh_eq g t t p] in
    oc_sizes k /\
    (!s. lh_fs s ==> ?b. !cap. b <= cap ==>
       ?ds. lh_validated_claim test m gs s cap ds)
    ==> !r. ?ds b.
       ALL (\d. lh_fs (FST (SND d)) /\ ALL lh_fs (SND (SND d))) ds /\
       (!cap. b <= cap ==> lh_validated_claim test m gs r cap ds) /\
       (!raw. let l = MAP lh_wr_node ds in
              let w = lh_wr_table k raw l in
         lh_wr_tests k raw l ==>
         !d. lh_fits k w r g d ==>
             lh_eval k w r d p IN lh_class k 0 /\
             lh_eval k w r d t IN lh_el k (lh_eval k w r d p) /\
             lh_code_holds k (lh_eval k w r d p))`;;
