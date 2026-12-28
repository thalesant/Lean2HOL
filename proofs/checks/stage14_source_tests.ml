(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_SAFE_VECTOR; LH_EXACT_COVER; LH_UNUSED_LEVEL_RECORD;
     LH_CANONICAL_ROW_DATA; LH_CHILD_CONTEXTS; LH_COMPARE_ORIGINAL_ROW;
     LH_COVER_NECESSARY; LH_COVER_SUFFICIENT; LH_GRANT_CRITERION;
     LH_SIBLING_GRANTS; LH_SPLIT_GRANT_OBSTRUCTION; LH_GRANT_RAW_TEST;
     LH_COVER_ADVANCE; LH_BOUNDED_PROP; LH_BOUNDED_PROOF_FIELD;
     LH_ACTUAL_PROPOSITION; LH_SINGLETON_SEMANTIC_TEST; LH_UNUSED_LEVEL_ADMIT;
     LH_TEMPLATE_HAS_PROP; LH_PROGRAM_TERM_KEY; LH_TEMPLATE_GAP;
     LH_CHILD_SPINE; LH_GENERATED_MATCH; LH_PROJECT_CHECKED_ROW;
     LH_PROJECT_ROWS; LH_PROJECT_PACK; LH_GENERATED_TUPLE;
     LH_ORIGINAL_LAYER; LH_RETAIN_ORIGINAL_ROW] in
  if List.length results <> 29 || List.length (List.sort_uniq compare results) <> 29
  then failwith "stage 14 source_tests inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 source_tests result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_COVER_NECESSARY" LH_COVER_NECESSARY
    `!P:A list->bool wanted rows.
    ~(rows = []) /\ ALL P rows /\
    (!x. MEM x (lh_concat_map I rows) <=> MEM x wanted)
    ==> lh_exact_cover P wanted`;
  lh_check "LH_COVER_SUFFICIENT" LH_COVER_SUFFICIENT
    `!P:A list->bool wanted. lh_exact_cover P wanted
    ==> ?rows. ~(rows = []) /\ ALL P rows /\
              (!x. MEM x (lh_concat_map I rows) <=> MEM x wanted)`;
  lh_check "LH_GRANT_CRITERION" LH_GRANT_CRITERION
    `!catalog cap e tx items wanted.
    (?rows. lh_step_check catalog cap e (tx,items,rows) /\
            (!x. MEM x (lh_concat_map I rows) <=> MEM x wanted)) <=>
    lh_exact_cover (\gs. ?s. lh_payload catalog cap e tx items s gs) wanted`;
  lh_check "LH_SIBLING_GRANTS" LH_SIBLING_GRANTS
    `!catalog cap e tx items wanted c d n u v ns.
    lh_exact_cover (\gs. ?s. lh_payload catalog cap e tx items s gs) wanted /\
    MEM (lh_sig c n u) items /\ MEM (lh_sig d n v) items /\
    (!m t. MEM (lh_sig c m t) items ==> m = n) /\ MEM (lh_checked c ns) wanted
    ==> MEM (lh_checked d ns) wanted`;
  lh_check "LH_SPLIT_GRANT_OBSTRUCTION" LH_SPLIT_GRANT_OBSTRUCTION
    `!catalog cap e tx items wanted c d u v.
    MEM (lh_sig c 1 u) items /\ MEM (lh_sig d 1 v) items /\
    (!m t. MEM (lh_sig c m t) items ==> m = 1) /\
    MEM (lh_checked c [0]) wanted /\ MEM (lh_checked d [1]) wanted /\
    ~MEM (lh_checked d [0]) wanted
    ==> ~(?rows. lh_step_check catalog cap e (tx,items,rows) /\
                 (!x. MEM x (lh_concat_map I rows) <=> MEM x wanted))`;
  lh_check "LH_GRANT_RAW_TEST" LH_GRANT_RAW_TEST
    `!k:num->A->bool w raw items wanted rows tx.
    (!x. MEM x (lh_concat_map I rows) <=> MEM x wanted)
    ==> (lh_raw_test k w raw (lh_contribution (tx,items,rows)) tx <=>
         lh_raw_test k w raw (APPEND items wanted) tx)`;
  lh_check "LH_COVER_ADVANCE" LH_COVER_ADVANCE
    `!k:num->A->bool cap xs tx items wanted.
    let e = lh_record_run [] xs and h = lh_concrete_handler k in
    lh_program lh_catalog cap [] xs /\
    lh_exact_cover (\gs. ?s. lh_payload lh_catalog cap e tx items s gs) wanted
    ==> ?rows. let l = APPEND xs [(tx,items,rows)] in
        lh_program lh_catalog cap [] l /\
        (!x. MEM x (lh_concat_map I rows) <=> MEM x wanted) /\
        (!raw. let w = lh_prefix_table k raw h xs in
          (lh_ax k raw h [] (lh_initial k) l <=>
           lh_ax k raw h [] (lh_initial k) xs /\ lh_raw_test k w raw (APPEND items wanted) tx) /\
          (oc_sizes k /\ lh_ax k raw h [] (lh_initial k) xs /\
           lh_raw_test k w raw (APPEND items wanted) tx
           ==> lh_interpretation k (lh_record_run [] l) (lh_prefix_table k raw h l)))`;
  lh_check "LH_BOUNDED_PROP" LH_BOUNDED_PROP
    `!e m r cap g a u. 0 < cap /\ lh_lequiv u lh_zero /\
    lh_has (lh_derives e m r cap) g a (lh_sort_tm u)
    ==> lh_has (lh_derives e m r cap) g a (lh_sort_tm lh_zero)`;
  lh_check "LH_BOUNDED_PROOF_FIELD" LH_BOUNDED_PROOF_FIELD
    `!e m r cap g a u.
    0 < cap /\ lh_lequiv u lh_zero /\ lh_has (lh_derives e m r cap) g a (lh_sort_tm u) /\
    (!s. ?b. !n. b <= n ==> lh_has (lh_derives (CONS lh_templates e) m s n) g a (lh_sort_tm lh_zero))
    ==> lh_proof_field e m r cap g a`;
  lh_check "LH_ACTUAL_PROPOSITION" LH_ACTUAL_PROPOSITION
    `!k:num->A->bool w e m r cap g a u d.
    oc_sizes k /\ lh_live k e w /\ lh_fits k w r g d /\
    lh_has (lh_derives e m r cap) g a (lh_sort_tm u) /\ lh_leval r u = 0
    ==> lh_eval k w r d a IN lh_class k 0 /\
        (!x. x IN lh_el k (lh_eval k w r d a) ==> x = lh_star k)`;
  lh_check "LH_SINGLETON_SEMANTIC_TEST" LH_SINGLETON_SEMANTIC_TEST
    `!k:num->A->bool w e m r cap g a u h d.
    oc_sizes k /\ lh_live k e w /\ lh_fits k w r g d /\ lh_leval r h = 0 /\
    lh_has (lh_derives e m r cap) g a (lh_sort_tm u) /\
    (lh_leval r u = 0 \/ lh_lle u h \/
     ?b. lh_has (lh_derives e m r b) g a (lh_sort_tm lh_zero))
    ==> lh_eval k w r d a IN lh_class k 0 /\
        (!x. x IN lh_el k (lh_eval k w r d a) ==> x = lh_star k)`;
  lh_check "LH_UNUSED_LEVEL_ADMIT" LH_UNUSED_LEVEL_ADMIT
    `lh_program lh_catalog 1 [] [lh_unused_level_record] /\
   lh_record_run [] [lh_unused_level_record] =
     [lh_sig 4 1 (lh_sort_tm lh_zero);lh_checked 4 [0]]`;
  lh_check "LH_TEMPLATE_HAS_PROP" LH_TEMPLATE_HAS_PROP
    `!m s n. let e = lh_record_run [] [lh_unused_level_record] in
    1 <= n ==> lh_has (lh_derives (CONS lh_templates e) m s n) []
      (lh_const_tm 4 [lh_succ lh_zero]) (lh_sort_tm lh_zero)`;
  lh_check "LH_PROGRAM_TERM_KEY" LH_PROGRAM_TERM_KEY
    `!l limit m r b g c u a.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\
    lh_has (lh_derives e m r b) g (lh_const_tm c [u]) a
    ==> MEM (lh_checked c [lh_leval r u]) e`;
  lh_check "LH_TEMPLATE_GAP" LH_TEMPLATE_GAP
    `let e = lh_record_run [] [lh_unused_level_record] in
    let a = lh_const_tm 4 [lh_succ lh_zero] in
    lh_program lh_catalog 1 [] [lh_unused_level_record] /\
    (!m s. ?b. !n. b <= n ==> lh_has (lh_derives (CONS lh_templates e) m s n) [] a (lh_sort_tm lh_zero)) /\
    (!m s n g t. ~lh_has (lh_derives e m s n) g a t)`;
  lh_check "LH_CHILD_SPINE" LH_CHILD_SPINE
    `!r cap p g vs peers k n.
    let ss = lh_row_shapes vs k in
    lh_child_contexts r cap p g vs peers k
    ==> ALL2 (lh_answer_match r cap p g (lh_formals n) vs peers ss)
          (lh_children ss)
          (MAP (\j. lh_recur_call (lh_formals n) vs peers (LENGTH ss) j (EL j ss))
               (lh_children ss))`;
  lh_check "LH_GENERATED_MATCH" LH_GENERATED_MATCH
    `!r cap p g vs peers k n.
    lh_child_contexts r cap p g vs peers k
    ==> lh_row_match r cap p g (lh_formals n) vs peers k
          (lh_generated_row n vs peers k) (lh_row_body (lh_formals n) vs peers k)`;
  lh_check "LH_PROJECT_CHECKED_ROW" LH_PROJECT_CHECKED_ROW
    `!e n r cap ps vs v peers k row.
    lh_compare_original_row e n r cap ps vs v peers k row
    ==> lh_row_check e n r cap ps vs v peers k (lh_generated_row n vs peers k)`;
  lh_check "LH_PROJECT_ROWS" LH_PROJECT_ROWS
    `!js rows e n r cap ps vs v peers.
    ALL2 (lh_compare_original_row e n r cap ps vs v peers) js rows
    ==> ALL2 (lh_row_check e n r cap ps vs v peers) js (MAP (lh_generated_row n vs peers) js)`;
  lh_check "LH_PROJECT_PACK" LH_PROJECT_PACK
    `!e exp m r cap ps h wide vs n v peers tys originals.
    let normalized = MAP (lh_generated_row n vs peers) (lh_enum (lh_rows vs)) in
    m <= n /\ lh_lscope n v /\ lh_elim exp m r cap wide h v /\
    LENGTH peers = LENGTH vs /\ lh_fresh e peers /\
    ALL2 (lh_stored_sig ps vs v r cap (lh_derives e n r cap)) (lh_enum vs) tys /\
    ALL2 (lh_compare_original_row (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))
              n r cap ps vs v peers) (lh_enum (lh_rows vs)) originals
    ==> lh_pack_ok e exp m r cap ps h wide vs (lh_peers n v peers tys normalized) /\
        lh_publish vs (lh_peers n v peers tys normalized) =
        lh_publish vs (lh_peers n v peers tys originals) /\
        lh_peer_names (lh_peers n v peers tys normalized) =
        lh_peer_names (lh_peers n v peers tys originals)`;
  lh_check "LH_GENERATED_TUPLE" LH_GENERATED_TUPLE
    `!r s n ps vs l peers. list_of_seq r n = list_of_seq s n
    ==> lh_permit r (lh_generated_sigs n ps vs l peers) =
        lh_permit s (lh_generated_sigs n ps vs l peers)`;
  lh_check "LH_ORIGINAL_LAYER" LH_ORIGINAL_LAYER
    `!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows rho.
    let ps = lh_pars (HD fs) in
    let out = APPEND e (lh_permit rho (lh_skeleton m fs vs)) in
    let gen = APPEND out (lh_permit rho (lh_generated_sigs n ps vs l peers)) in
    let pub = lh_advance k raw (lh_concrete_handler k) e w a in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows /\
    list_of_seq s n = list_of_seq rho n
    ==> oc_sizes k /\ lh_live k gen pub`;
  lh_check "LH_RETAIN_ORIGINAL_ROW" LH_RETAIN_ORIGINAL_ROW
    `!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows rho b j i c t ss rhs.
    let ps = lh_pars (HD fs) in
    let out = APPEND e (lh_permit rho (lh_skeleton m fs vs)) in
    let gen = APPEND out (lh_permit rho (lh_generated_sigs n ps vs l peers)) in
    let pub = lh_advance k raw (lh_concrete_handler k) e w a in
    let g = APPEND (lh_shared ps vs l)
              (lh_tren (\z. lh_width vs + z) (lh_fields (lh_row_ctor vs j))) in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows /\
    list_of_seq s n = list_of_seq rho n /\
    lh_compare_original_row gen n rho b ps vs l peers j (i,c,t,ss,rhs)
    ==> t = j /\ lh_holds k pub rho g (lh_row_body (lh_formals n) vs peers j) rhs
                     (lh_method_result vs j (lh_width vs) 0)`;;
