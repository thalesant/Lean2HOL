(* Audit every closed result and compare each proved statement. *)
let () =
  let results =
    [LH_PRESERVES_HISTORY; LH_INVARIANT_RUN; LH_PROGRAM_INTERFACE;
     LH_FOREIGN_SCHEDULE; LH_HISTORY_INTERFACE] in
  if List.length results <> 5 || List.length (List.sort_uniq compare results) <> 5
  then failwith "Stage 14 interface inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 interface result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_INVARIANT_RUN" LH_INVARIANT_RUN
    `!l k:num->A->bool handler raw cap invp xs e w.
    oc_sizes k /\ lh_preserves_history k handler raw cap invp /\ invp xs e w /\
    lh_live k e w /\ lh_indexed e /\ lh_program lh_catalog cap e l /\
    lh_ax k raw handler e w l
    ==> lh_remaining k raw handler e w l`;
  lh_check "LH_PROGRAM_INTERFACE" LH_PROGRAM_INTERFACE
    `!k:num->A->bool handler.
    oc_sizes k /\ (!raw cap. ?invp. lh_preserves_history k handler raw cap invp)
    ==> !l cap. lh_program lh_catalog cap [] l
    ==> !raw. lh_ax k raw handler [] (lh_initial k) l ==>
         let e = lh_record_run [] l in
         let w = lh_build k raw handler [] (lh_initial k) l in
         lh_live k e w /\
         (!m s b g x y t. lh_derives e m s b (lh_eq g x y t) ==> lh_holds k w s g x y t) /\
         (!xs ys. l = APPEND xs ys ==>
            lh_agrees (lh_vocab (lh_record_run [] xs))
               (lh_build k raw handler [] (lh_initial k) xs) w)`;
  lh_check "LH_FOREIGN_SCHEDULE" LH_FOREIGN_SCHEDULE
    `!ds catalog r cap. r 0 = 1
    ==> ~lh_archive catalog r cap [] ds [lh_level_record]`;
  lh_check "LH_HISTORY_INTERFACE" LH_HISTORY_INTERFACE
    `!k:num->A->bool handler.
    oc_sizes k /\ (!raw cap. ?invp. lh_preserves_history k handler raw cap invp)
    ==> !ds r cap e. lh_admitted lh_catalog r cap ds e
    ==> ?l. lh_archive lh_catalog r cap [] ds l /\ lh_program lh_catalog cap [] l /\
       e = lh_record_run [] l /\
       (!raw. lh_ax k raw handler [] (lh_initial k) l ==>
         let w = lh_build k raw handler [] (lh_initial k) l in
         lh_live k e w /\
         (!m s b g x y t. lh_derives e m s b (lh_eq g x y t) ==> lh_holds k w s g x y t) /\
         (!xs ys. l = APPEND xs ys ==>
            lh_agrees (lh_vocab (lh_record_run [] xs))
               (lh_build k raw handler [] (lh_initial k) xs) w))`;;
