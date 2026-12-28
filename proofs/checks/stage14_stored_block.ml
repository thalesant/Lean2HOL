(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_WR_DOMAINS; LH_WR_PAIRS; LH_WR_SIG;
     LH_WR_ROW; LH_WR_PACK; LH_EXEC_PACK;
     LH_WR_INSTALL; LH_WR_TRANSACTION; LH_EXEC_TX;
     LH_WR_DOMAIN_STEP; LH_WR_CONTEXT; LH_WR_ALIGNMENT;
     LH_WR_SIG_CHECK; LH_WR_UNDER; LH_WR_INPUTS;
     LH_WR_ROW_CHECK; LH_WR_PUBLIC; LH_WR_COMPARISONS;
     LH_SOURCE_STORED; LH_WR_PACKS; LH_WR_PACK_BOUND;
     LH_WR_INSTALL_BOUND; LH_WR_TRANSACTION_BOUND] in
  if List.length results <> 23 || List.length (List.sort_uniq compare results) <> 23
  then failwith "stage 14 stored_block inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 stored_block result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_WR_DOMAIN_STEP" LH_WR_DOMAIN_STEP
    `!z zs r cap p g. lh_wr_domains r cap p g (CONS z zs) ==>
     ?a. z = lh_assume a /\ lh_form r cap p g a /\
         lh_wr_domains r cap p (lh_ext g a) zs`;
  lh_check "LH_WR_CONTEXT" LH_WR_CONTEXT
    `!es e m r cap g. lh_derives e m r cap (lh_ctx g) /\
      lh_wr_domains r cap (lh_derives e m r cap) g es
    ==> lh_derives e m r cap (lh_ctx (APPEND g es)) /\
        lh_align r cap (lh_derives e m r cap) g es es`;
  lh_check "LH_WR_ALIGNMENT" LH_WR_ALIGNMENT
    `!es ds r cap p g. lh_wr_pairs r cap p g es ds ==> lh_align r cap p g es ds`;
  lh_check "LH_WR_SIG_CHECK" LH_WR_SIG_CHECK
    `!ps vs v r cap e n i pair.
    lh_wr_sig ps vs v r cap (lh_derives e n r cap) i pair
    ==> lh_stored_sig ps vs v r cap (lh_derives e n r cap) i pair`;
  lh_check "LH_WR_UNDER" LH_WR_UNDER
    `!es r peers. lh_absent peers (lh_close (lh_tren r es) (lh_sort_tm lh_zero)) <=>
                lh_absent peers (lh_close es (lh_sort_tm lh_zero))`;
  lh_check "LH_WR_INPUTS" LH_WR_INPUTS
    `!es peers. ALL (\z. ?a. z = lh_assume a /\ lh_absent peers a) es
     ==> lh_absent peers (lh_close es (lh_sort_tm lh_zero))`;
  lh_check "LH_WR_ROW_CHECK" LH_WR_ROW_CHECK
    `!e n r cap ps vs v peers k row. lh_wr_row e n r cap ps vs v peers k row
    ==> lh_compare_original_row e n r cap ps vs v peers k row`;
  lh_check "LH_WR_PUBLIC" LH_WR_PUBLIC
    `!a vs. lh_publish vs (lh_canonical_pack vs a) = lh_publish vs a /\
           lh_peer_names (lh_canonical_pack vs a) = lh_peer_names a`;
  lh_check "LH_WR_COMPARISONS" LH_WR_COMPARISONS
    `!cap top. cap <= top ==>
    !e n r ps vs v peers tys rows.
     ALL2 (lh_wr_sig ps vs v r cap (lh_derives e n r cap)) (lh_enum vs) tys /\
     ALL2 (lh_wr_row (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))
              n r cap ps vs v peers) (lh_enum (lh_rows vs)) rows
     ==> ALL2 (lh_stored_sig ps vs v r top (lh_derives e n r top)) (lh_enum vs) tys /\
         ALL2 (lh_compare_original_row (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))
              n r top ps vs v peers) (lh_enum (lh_rows vs)) rows`;
  lh_check "LH_SOURCE_STORED" LH_SOURCE_STORED
    `!a e exp m r cap ps h wide vs.
    lh_submitted_pack e exp m r cap ps h wide vs a
    ==> lh_publish vs (lh_canonical_pack vs a) = lh_publish vs a /\
        lh_peer_names (lh_canonical_pack vs a) = lh_peer_names a /\
        lh_wr_event (\top. lh_pack_ok e exp m r top ps h wide vs (lh_canonical_pack vs a))`;
  lh_check "LH_WR_PACKS" LH_WR_PACKS
    `!packs vs. lh_concat_map (lh_publish vs) (MAP (lh_canonical_pack vs) packs) =
                lh_concat_map (lh_publish vs) packs /\
              lh_concat_map lh_peer_names (MAP (lh_canonical_pack vs) packs) =
                lh_concat_map lh_peer_names packs`;
  lh_check "LH_WR_PACK_BOUND" LH_WR_PACK_BOUND
    `!packs e exp m r cap ps h wide vs.
     ALL (lh_submitted_pack e exp m r cap ps h wide vs) packs ==>
     lh_wr_event (\top. ALL (lh_pack_ok e exp m r top ps h wide vs)
                           (MAP (lh_canonical_pack vs) packs))`;
  lh_check "LH_WR_INSTALL_BOUND" LH_WR_INSTALL_BOUND
    `!e m r cap fs keys hits wide vs packs out.
    lh_submitted_install e m r cap fs keys hits wide vs packs out ==>
    lh_wr_event (\top. lh_install e m r top fs keys hits wide vs
                                  (MAP (lh_canonical_pack vs) packs) out)`;
  lh_check "LH_WR_TRANSACTION_BOUND" LH_WR_TRANSACTION_BOUND
    `!tx catalog e r cap out. lh_submitted_tx catalog e r cap tx out ==>
     lh_wr_event (\top. lh_transaction catalog e r top (lh_canonical_tx tx) out)`;;
