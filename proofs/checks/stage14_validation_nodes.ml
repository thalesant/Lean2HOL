(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_WR_SYNTAX; LH_WR_PUBLIC_ITEMS; LH_WR_EXPANDED;
     LH_WR_NODE; LH_WR_VALIDATIONS; LH_WR_LEVEL_RECORD;
     LH_WR_COLLECT; LH_WR_AUXILIARY; LH_WR_POLYMORPHIC;
     LH_WR_NO_GRANTS; LH_WR_ERASE_ITEMS; LH_WR_ERASE_RUN;
     LH_WR_DETERMINED; LH_WR_PUBLIC_LIST; LH_WR_EXPANDED_SYNTAX;
     LH_SOURCE_STATUS; LH_WR_EXTENSION; LH_WR_MERGE;
     LH_WR_EXTRACT; LH_WR_FAMILY; LH_VALIDATED_HISTORY;
     LH_WR_MISSING_KEY; LH_WR_FOREIGN; LH_WR_DOMAINS_CONS;
     LH_WR_FROM_ALIGN; LH_WR_PAIRS_SELF; LH_WR_SELF_SIG;
     LH_WR_TWO_PACK; LH_WR_TWO_STEP; LH_WR_TWO_HISTORY] in
  if List.length results <> 30 || List.length (List.sort_uniq compare results) <> 30
  then failwith "stage 14 validation_nodes inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 validation_nodes result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_WR_COLLECT" LH_WR_COLLECT
    `!e. ?xs. !c ns. MEM (lh_checked c ns) e ==> MEM (c,ns) xs`;
  lh_check "LH_WR_AUXILIARY" LH_WR_AUXILIARY
    `!e env. lh_wr_syntax e = lh_wr_syntax env
    ==> ?xs. lh_wr_scope e (APPEND (lh_wr_keys xs) env)`;
  lh_check "LH_WR_POLYMORPHIC" LH_WR_POLYMORPHIC
    `!env m g a.
    (!s t. lh_wr_syntax (env s) = lh_wr_syntax (env t)) /\
    (!s. ?b. !n. b <= n ==> lh_has (lh_derives (env s) m s n) g a (lh_sort_tm lh_zero))
    ==> !r. lh_wr_status (env r) m r g a`;
  lh_check "LH_WR_NO_GRANTS" LH_WR_NO_GRANTS
    `!items s. lh_wr_syntax (lh_grants s items) = []`;
  lh_check "LH_WR_ERASE_ITEMS" LH_WR_ERASE_ITEMS
    `!ss items. lh_wr_syntax (lh_concat_map (\s. lh_grants s items) ss) = []`;
  lh_check "LH_WR_ERASE_RUN" LH_WR_ERASE_RUN
    `!l e. lh_wr_syntax (lh_wr_run e l) =
     APPEND (lh_wr_syntax e) (lh_wr_syntax (lh_concat_map I (MAP (\a. FST (SND a)) l)))`;
  lh_check "LH_WR_DETERMINED" LH_WR_DETERMINED
    `!tx catalog e r cap items.
    lh_submitted_tx catalog e r cap tx (APPEND e items) ==> items = lh_wr_public_items tx`;
  lh_check "LH_WR_PUBLIC_LIST" LH_WR_PUBLIC_LIST
    `!l catalog cap e. lh_wr_history catalog cap e l
    ==> MAP (\a. FST (SND a)) l = MAP lh_wr_public_items (MAP FST l)`;
  lh_check "LH_WR_EXPANDED_SYNTAX" LH_WR_EXPANDED_SYNTAX
    `!l txs catalog m fs s cap.
    lh_wr_history catalog cap [] (l s) /\ MAP FST (l s) = txs
    ==> lh_wr_syntax (lh_wr_expanded l m fs s) =
        APPEND (lh_wr_syntax (lh_concat_map I (MAP lh_wr_public_items txs)))
               (lh_wr_syntax (lh_headers m fs))`;
  lh_check "LH_SOURCE_STATUS" LH_SOURCE_STATUS
    `!l txs catalog m fs g a.
    (!s. MAP FST (l s) = txs /\
         ?b. lh_wr_history catalog b [] (l s) /\
           lh_has (lh_derives (lh_wr_expanded l m fs s) m s b) g a (lh_sort_tm lh_zero))
    ==> !r. lh_wr_status (lh_wr_expanded l m fs r) m r g a`;
  lh_check "LH_WR_EXTENSION" LH_WR_EXTENSION
    `!tx catalog e s cap out. lh_submitted_tx catalog e s cap tx out
    ==> out = APPEND e (lh_wr_public_items tx)`;
  lh_check "LH_WR_MERGE" LH_WR_MERGE
    `!d catalog cap e.
    lh_wr_step catalog cap e (lh_wr_node d) <=>
      !s. s = FST (SND d) \/ MEM s (SND (SND d))
          ==> ?out. lh_submitted_tx catalog e s cap (FST d) out`;
  lh_check "LH_WR_EXTRACT" LH_WR_EXTRACT
    `!ds catalog cap e. lh_wr_validations catalog cap e ds <=>
    lh_wr_history catalog cap e (MAP lh_wr_node ds)`;
  lh_check "LH_WR_FAMILY" LH_WR_FAMILY
    `!ds txs catalog m fs g a.
    (!s. MAP FST (ds s) = txs /\
         ?b. lh_wr_validations catalog b [] (ds s) /\
           lh_has (lh_derives
              (APPEND (lh_wr_run [] (MAP lh_wr_node (ds s))) (lh_permit s (lh_headers m fs)))
              m s b) g a (lh_sort_tm lh_zero))
    ==> !r. lh_wr_status
             (APPEND (lh_wr_run [] (MAP lh_wr_node (ds r))) (lh_permit r (lh_headers m fs)))
             m r g a`;
  lh_check "LH_VALIDATED_HISTORY" LH_VALIDATED_HISTORY
    `!k:num->A->bool raw cap ds.
    let l = MAP lh_wr_node ds in
    oc_sizes k /\ lh_wr_validations lh_catalog cap [] ds /\ lh_wr_tests k raw l
    ==> lh_interpretation k (lh_wr_run [] l) (lh_wr_table k raw l) /\
        (!xs ys. ds = APPEND xs ys ==>
          let old = lh_wr_run [] (MAP lh_wr_node xs) in
          let u = lh_wr_table k raw (MAP lh_wr_node xs) in
          lh_interpretation k old u /\ lh_agrees (lh_vocab old) u (lh_wr_table k raw l))`;
  lh_check "LH_WR_MISSING_KEY" LH_WR_MISSING_KEY
    `!m r. ~lh_wr_status (lh_record_run [] [lh_unused_level_record]) m r []
                    (lh_const_tm 4 [lh_succ lh_zero])`;
  lh_check "LH_WR_FOREIGN" LH_WR_FOREIGN
    `!catalog r. r 0 = 1 ==>
     lh_wr_history catalog 1 [] [lh_wr_level_record] /\
     MAP lh_wr_record [lh_wr_level_record] = [lh_level_record] /\
     (!ds. ~lh_archive catalog r 1 [] ds (MAP lh_wr_record [lh_wr_level_record])) /\
     lh_derives (lh_wr_run [] [lh_wr_level_record]) 1 r 1
        (lh_eq [] (lh_const_tm 4 [lh_zero]) (lh_const_tm 4 [lh_zero]) (lh_sort_tm lh_zero))`;
  lh_check "LH_WR_DOMAINS_CONS" LH_WR_DOMAINS_CONS
    `!a zs r cap p g. lh_form r cap p g a /\ lh_wr_domains r cap p (lh_ext g a) zs
     ==> lh_wr_domains r cap p g (CONS (lh_assume a) zs)`;
  lh_check "LH_WR_FROM_ALIGN" LH_WR_FROM_ALIGN
    `!es r cap p g. lh_align r cap p g es es ==> lh_wr_domains r cap p g es`;
  lh_check "LH_WR_PAIRS_SELF" LH_WR_PAIRS_SELF
    `!es r cap p g. lh_wr_domains r cap p g es ==> lh_wr_pairs r cap p g es es`;
  lh_check "LH_WR_SELF_SIG" LH_WR_SELF_SIG
    `!ps vs v r cap p i. let pair = lh_peer_tel ps vs v i,lh_peer_result vs i in
    lh_stored_sig ps vs v r cap p i pair ==> lh_wr_sig ps vs v r cap p i pair`;
  lh_check "LH_WR_TWO_PACK" LH_WR_TWO_PACK
    `!r. lh_submitted_pack
     (APPEND lh_two_public (lh_grants r (APPEND (lh_headers 0 [lh_two_family])
                                                 (lh_con_sigs 0 [lh_two_family]))))
     (lh_permit r (lh_headers 0 [lh_two_family])) 0 r 3 [] (lh_succ lh_zero)
     [lh_two_family] lh_two_views lh_two_pack`;
  lh_check "LH_WR_TWO_STEP" LH_WR_TWO_STEP
    `!r. lh_wr_step lh_catalog 3 [] (lh_two_tx,lh_two_out,[r])`;
  lh_check "LH_WR_TWO_HISTORY" LH_WR_TWO_HISTORY
    `!k:num->A->bool raw r.
    let l = [(lh_two_tx,lh_two_out,[r])] in
    oc_sizes k ==> lh_wr_history lh_catalog 3 [] l /\
       lh_wr_run [] l = lh_permit r lh_two_out /\
       lh_interpretation k (lh_permit r lh_two_out) (lh_wr_table k raw l)`;;
