(* Audit all results and compare every lemma with its expected conclusion. *)
let () =
  let results =
    [LH_SELECT_CAP; LH_BACKS; LH_SELECT_LEVELS;
     LH_CAP_CHECK; LH_ROW_BACKING; LH_BACKING_EXISTS;
     LH_BACKING_KEY; LH_SELECT_SUPPORTED; LH_BACKS_ISSUE;
     LH_HISTORY_SELECTION; LH_SHORT_KEY; LH_SELECT_RESTRICT;
     LH_SELECT_SCOPED; LH_BACKED_INSTALL; LH_PEER_BASE;
     LH_SELECT_FOREIGN] in
  if List.length results <> 16 || List.length (List.sort_uniq compare results) <> 16
  then failwith "Stage 14 selection inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 selection result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_CAP_CHECK" LH_CAP_CHECK
    `!cap e a. lh_step_check lh_catalog cap e a
    ==> lh_step_check lh_catalog (lh_select_cap e a) e a`;
  lh_check "LH_ROW_BACKING" LH_ROW_BACKING
    `!cap e a gs. lh_step_check lh_catalog cap e a /\ MEM gs (SND (SND a))
    ==> ?s. lh_backs e a s /\ gs = lh_grants s (FST (SND a))`;
  lh_check "LH_BACKING_EXISTS" LH_BACKING_EXISTS
    `!cap e a. lh_step_check lh_catalog cap e a ==> ?s. lh_backs e a s`;
  lh_check "LH_BACKING_KEY" LH_BACKING_KEY
    `!cap e a c ns. lh_prepared e /\ lh_indexed e /\
    lh_step_check lh_catalog cap e a /\ MEM (lh_checked c ns) (lh_contribution a)
    ==> ?s t. lh_backs e a s /\ MEM (lh_sig c (LENGTH ns) t) (FST (SND a)) /\
              list_of_seq s (LENGTH ns) = ns`;
  lh_check "LH_SELECT_SUPPORTED" LH_SELECT_SUPPORTED
    `!e a ns. (?s. lh_backs e a s /\ list_of_seq s (LENGTH ns) = ns)
    ==> lh_backs e a (lh_select_levels e a ns) /\
        list_of_seq (lh_select_levels e a ns) (LENGTH ns) = ns`;
  lh_check "LH_BACKS_ISSUE" LH_BACKS_ISSUE
    `!e a s c n t. lh_backs e a s /\ MEM (lh_sig c n t) (FST (SND a))
    ==> MEM (lh_checked c (list_of_seq s n)) (lh_contribution a)`;
  lh_check "LH_HISTORY_SELECTION" LH_HISTORY_SELECTION
    `!cap e a c ns. lh_prepared e /\ lh_indexed e /\
    lh_step_check lh_catalog cap e a /\ MEM (lh_checked c ns) (lh_contribution a)
    ==> let r = lh_select_levels e a ns in
        lh_backs e a r /\ list_of_seq r (LENGTH ns) = ns /\
        (?t. MEM (lh_sig c (LENGTH ns) t) (FST (SND a))) /\
        (!d t. MEM (lh_sig d (LENGTH ns) t) (FST (SND a))
               ==> MEM (lh_checked d ns) (lh_contribution a))`;
  lh_check "LH_SHORT_KEY" LH_SHORT_KEY
    `!r s:num->num m n. m <= n /\ list_of_seq r n = list_of_seq s n
    ==> list_of_seq r m = list_of_seq s m`;
  lh_check "LH_SELECT_RESTRICT" LH_SELECT_RESTRICT
    `!e a s m n. lh_backs e a s /\ m <= n
    ==> let r = lh_select_levels e a (list_of_seq s n) in
        let b = lh_select_levels e a (list_of_seq r m) in
        lh_backs e a r /\ lh_backs e a b /\
        b = lh_select_levels e a (list_of_seq s m) /\
        list_of_seq r n = list_of_seq s n /\
        list_of_seq b m = list_of_seq r m`;
  lh_check "LH_SELECT_SCOPED" LH_SELECT_SCOPED
    `!e a s k:num->A->bool w d m n t.
    lh_backs e a s /\ m <= n /\ lh_uscope m t
    ==> let r = lh_select_levels e a (list_of_seq s n) in
        let b = lh_select_levels e a (list_of_seq r m) in
        lh_eval k w b d t = lh_eval k w r d t /\
        lh_eval k w r d t = lh_eval k w s d t`;
  lh_check "LH_BACKED_INSTALL" LH_BACKED_INSTALL
    `!e a s m fs ks hits wide vs packs.
    lh_backs e a s /\ FST a = lh_inductives m fs ks hits wide vs packs
    ==> lh_install e m s (lh_select_cap e a) fs ks hits wide vs packs
          (APPEND e (FST (SND a)))`;
  lh_check "LH_PEER_BASE" LH_PEER_BASE
    `!e a s m fs ks hits wide vs packs n v peers tys rows.
    lh_backs e a s /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_peers n v peers tys rows) packs
    ==> let r = lh_select_levels e a (list_of_seq s n) in
        let b = lh_select_levels e a (list_of_seq r m) in
        m <= n /\ b = lh_select_levels e a (list_of_seq s m) /\
        list_of_seq b m = list_of_seq r m /\
        lh_install e m b (lh_select_cap e a) fs ks hits wide vs packs
          (APPEND e (FST (SND a))) /\
        lh_pack_ok (APPEND e (lh_permit r (lh_skeleton m fs vs)))
          (APPEND e (lh_permit r (lh_headers m wide))) m r (lh_select_cap e a)
          (lh_pars (HD fs)) (lh_height (HD fs)) wide vs (lh_peers n v peers tys rows)`;
  lh_check "LH_SELECT_FOREIGN" LH_SELECT_FOREIGN
    `lh_backs [] lh_level_record (lh_select_levels [] lh_level_record [0]) /\
   lh_select_levels [] lh_level_record [0] 0 = 0`;;
