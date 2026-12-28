(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PRIVATE_CALL_UNIQUE; LH_KEY_OLDER; LH_HIT_LINK;
     LH_HIT_SELECTED; LH_SELECTED_HITS; LH_SORT_TELESCOPE_CLEAR;
     LH_CLEAR_PARAMETERS; LH_HEADER_PARAMETER_CLEAR; LH_SELECTED_MASK;
     LH_INSTALLED_SELECTED_HEADS; LH_PRIVATE_HIT; LH_PRIVATE_SCAN_HEADS;
     LH_EARLIER_SCAN_HEADS; LH_LATER_SCAN_HEADS; LH_K52_FEED;
     LH_ORIGIN_PARAMETERS; LH_WIDE_VOCAB; LH_PRIVATE_KEY;
     LH_ALIAS_REBASE; LH_REBASED_HITS] in
  if List.length results <> 20 || List.length (List.sort_uniq compare results) <> 20
  then failwith "stage 14 selected_headers inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 selected_headers result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PRIVATE_CALL_UNIQUE" LH_PRIVATE_CALL_UNIQUE
    `!q ks gs us qs f hs ts args a.
    let links = lh_concat_map (lh_sibling_list q) ks in
    PAIRWISE (\i j. ~(i = j)) (MAP FST links) /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs /\
    MEM (lh_nested hs ts args) ks /\ MEM a hs /\
    q (lh_nested gs us qs) (lh_name f) = q (lh_nested hs ts args) (lh_name a)
    ==> lh_call (lh_name f) us qs = lh_call (lh_name a) ts args`;
  lh_check "LH_KEY_OLDER" LH_KEY_OLDER
    `!e m r cap fs ps h ks hits wide vs gs us qs f.
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs ==> lh_older e (lh_name f) gs`;
  lh_check "LH_HIT_LINK" LH_HIT_LINK
    `!l limit e m r cap fs ps h ks hits wide vs q roots bundles gs us qs f hs ts args c n zs.
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ lh_fresh e (lh_names wide) /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs /\
    MEM (lh_found (lh_nested hs ts args) c n zs) hits
    ==> (q (lh_nested hs ts args) c = q (lh_nested gs us qs) (lh_name f) <=>
          lh_call c ts args = lh_call (lh_name f) us qs)`;
  lh_check "LH_HIT_SELECTED" LH_HIT_SELECTED
    `!l limit e m r cap fs ks hits wide vs packs out q roots bundles i.
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    i < LENGTH wide /\ ~(i < LENGTH fs)
    ==> !hs ts args c n zs. MEM (lh_found (lh_nested hs ts args) c n zs) hits
         ==> (q (lh_nested hs ts args) c = lh_name (EL i wide) <=>
              lh_call c ts args = lh_catalogue_prefix e wide vs i)`;
  lh_check "LH_SELECTED_HITS" LH_SELECTED_HITS
    `!k:num->A->bool v r N K H m cap fs ps e q hits d B label i.
    let c = lh_name (EL i fs) and p = (lh_formals m,LENGTH ps) in
    i < LENGTH fs /\ lh_selected_scope k v e m r cap fs ps N K H label i /\
    (!hs ts args a n zs. MEM (lh_found (lh_nested hs ts args) a n zs) hits
        ==> (q (lh_nested hs ts args) a = c <=> lh_call a ts args = B)) /\
    lh_clear N (lh_eval k v r d) (lh_const_tm c (lh_formals m)) (lh_vars (LENGTH ps) 0)
    ==> lh_selected_heads k v r N K H p q hits d B (label i) (LENGTH (lh_indices (EL i fs)))`;
  lh_check "LH_SORT_TELESCOPE_CLEAR" LH_SORT_TELESCOPE_CLEAR
    `!es k:num->A->bool v e m r cap g h d y N.
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es /\ lh_fits k v r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    y IN lh_el k (lh_eval k v r d (lh_close es (lh_sort_tm h)))
    ==> ~N y`;
  lh_check "LH_CLEAR_PARAMETERS" LH_CLEAR_PARAMETERS
    `!ts k:num->A->bool v e m r cap g level d u N base f ps rs.
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_binders (APPEND ps rs) /\
    lh_n2 e m r cap g (APPEND ps rs) /\ lh_fits k v r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    lh_walk_fields k v r d ps (MAP (lh_eval k v r base) ts) u /\
    lh_eval k v r base f IN lh_el k (lh_eval k v r d (lh_close (APPEND ps rs) (lh_sort_tm level)))
    ==> lh_clear N (lh_eval k v r base) f ts`;
  lh_check "LH_HEADER_PARAMETER_CLEAR" LH_HEADER_PARAMETER_CLEAR
    `!k:num->A->bool v e m r cap fs ps h i xs d N.
    oc_sizes k /\ lh_realization k v e m r cap /\
    lh_live k (APPEND e (lh_permit r (lh_headers m fs))) v /\
    lh_check_families e m r cap fs ps h /\ i < LENGTH fs /\
    lh_walk_fields k v r (\j. lh_star k) ps xs d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7)
    ==> lh_clear N (lh_eval k v r d) (lh_const_tm (lh_name (EL i fs)) (lh_formals m))
          (lh_vars (LENGTH ps) 0)`;
  lh_check "LH_SELECTED_MASK" LH_SELECTED_MASK
    `!k:num->A->bool v e m r cap fs ps N J G label i.
    lh_selected_scope k v e m r cap fs ps N J G label i
    ==> !x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7`;
  lh_check "LH_INSTALLED_SELECTED_HEADS" LH_INSTALLED_SELECTED_HEADS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d N J G label i l limit.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let v = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ i < LENGTH wide /\ ~(i < LENGTH fs) /\
    lh_selected_scope k v exp m r cap wide ps N J G label i
    ==> lh_selected_heads k v r N J G (lh_formals m,LENGTH ps) q hits d
          (lh_catalogue_prefix e wide vs i) (label i) (LENGTH (lh_indices (EL i wide)))`;
  lh_check "LH_PRIVATE_HIT" LH_PRIVATE_HIT
    `!e m fs ps ks hits wide q roots bundles gs us qs f n zs.
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    MEM (lh_found (lh_nested gs us qs) f n zs) hits
    ==> MEM (q (lh_nested gs us qs) f) (MAP FST (lh_concat_map (lh_sibling_list q) ks)) /\
        ?j. j < LENGTH wide /\ q (lh_nested gs us qs) f = lh_name (EL j wide)`;
  lh_check "LH_PRIVATE_SCAN_HEADS" LH_PRIVATE_SCAN_HEADS
    `!G:lh_symbol->A lh_note->bool e m r fs ps ks hits wide q roots bundles pick.
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!f gs us. lh_older e f gs ==> G (lh_global f (MAP (lh_leval r) us)) = {}) /\
    (!gs us qs f n zs j.
       MEM (lh_found (lh_nested gs us qs) f n zs) hits /\ ~pick (lh_call f us qs) /\
       j < LENGTH wide /\ q (lh_nested gs us qs) f = lh_name (EL j wide)
       ==> G (lh_global (lh_name (EL j wide)) (list_of_seq r m)) = {})
    ==> lh_scan_heads G r e (lh_formals m,LENGTH ps) q hits pick`;
  lh_check "LH_EARLIER_SCAN_HEADS" LH_EARLIER_SCAN_HEADS
    `!G:lh_symbol->A lh_note->bool e m r fs ps ks hits wide q roots bundles.
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!f gs us. lh_older e f gs ==> G (lh_global f (MAP (lh_leval r) us)) = {}) /\
    (!j. j < LENGTH wide ==> G (lh_global (lh_name (EL j wide)) (list_of_seq r m)) = {})
    ==> lh_scan_heads G r e (lh_formals m,LENGTH ps) q hits (\z. F)`;
  lh_check "LH_LATER_SCAN_HEADS" LH_LATER_SCAN_HEADS
    `!G:lh_symbol->A lh_note->bool l limit e m r cap fs ks hits wide vs packs out q roots bundles i.
    let ps = lh_pars (HD fs) in
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ i < LENGTH wide /\ ~(i < LENGTH fs) /\
    (!f gs us. lh_older e f gs ==> G (lh_global f (MAP (lh_leval r) us)) = {}) /\
    (!j. j < LENGTH wide /\ ~(j = i) ==> G (lh_global (lh_name (EL j wide)) (list_of_seq r m)) = {})
    ==> lh_scan_heads G r e (lh_formals m,LENGTH ps) q hits
          (\z. z = lh_catalogue_prefix e wide vs i)`;
  lh_check "LH_K52_FEED" LH_K52_FEED
    `!e m r cap ps us qs f.
    lh_prepared e /\ lh_k52 e m r cap ps us qs f
    ==> !i. lh_reads (lh_vocab e) r (lh_feed lh_var qs i)`;
  lh_check "LH_ORIGIN_PARAMETERS" LH_ORIGIN_PARAMETERS
    `!k:num->A->bool v w e m r cap fs ps ks hits wide q roots bundles us qs f x d N K H.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let hidden = MAP FST (lh_concat_map (lh_sibling_list q) ks) in
    let s = lh_feed lh_var qs in
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) v w /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ lh_fresh e (lh_names wide) /\
    lh_k52 sigs m r cap ps us qs f /\
    (!i. i < LENGTH qs ==> lh_eval k v r d (s i) = x i) /\
    (!c ns. ~MEM c hidden ==> lh_pure (H (lh_global c ns))) /\
    (!bs. lh_pure (H (lh_bytes bs)))
    ==> !i. i < LENGTH qs ==> x i = lh_eval k w r d (s i) /\
             lh_pure (lh_notes k w r N K H d (\j. {}) (s i))`;
  lh_check "LH_WIDE_VOCAB" LH_WIDE_VOCAB
    `!e m r fs ps ks hits wide q roots bundles.
    lh_renaming e m fs ps ks hits wide q roots bundles
    ==> lh_vocab (APPEND e (lh_permit r (lh_headers m fs))) SUBSET
        lh_vocab (APPEND e (lh_permit r (lh_headers m wide)))`;
  lh_check "LH_PRIVATE_KEY" LH_PRIVATE_KEY
    `!e m r fs ps ks hits wide q roots bundles gs us qs f.
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs
    ==> lh_global (q (lh_nested gs us qs) (lh_name f)) (list_of_seq r m) IN
         lh_vocab (APPEND e (lh_permit r (lh_headers m wide)))`;
  lh_check "LH_ALIAS_REBASE" LH_ALIAS_REBASE
    `!k:num->A->bool v w e m r cap fs ps ks hits wide q roots bundles gs us qs f d.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let c = q (lh_nested gs us qs) (lh_name f) in
    let t = lh_call c (lh_formals m) (lh_vars (LENGTH ps) 0) in
    let b = lh_call (lh_name f) us qs in
    lh_renaming e m fs ps ks hits wide q roots bundles /\ MEM (lh_nested gs us qs) ks /\ MEM f gs /\
    lh_prepared sigs /\ lh_k52 sigs m r cap ps us qs f /\ lh_agrees (lh_vocab exp) v w /\
    lh_eval k v r d t = lh_eval k v r d b
    ==> lh_eval k w r d t = lh_eval k w r d b`;
  lh_check "LH_REBASED_HITS" LH_REBASED_HITS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d z.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_agrees (lh_vocab exp) u z
    ==> lh_live k exp z /\ lh_agrees (lh_vocab sigs) u z /\
        ALL (lh_hit_value k z r d (lh_formals m,LENGTH ps) q) hits`;;
