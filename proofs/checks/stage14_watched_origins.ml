(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_JOINT_WATCH; LH_GHOST_VALUE; LH_MUTE_HEADERS;
     LH_OVERLAY; LH_PUBLIC_NOTES; LH_COMPARISON_WATCHES;
     LH_WATCHED_BLOCK; LH_ORIGIN_SETUP; LH_GHOST_EXTENSION;
     LH_OVERLAY_PUBLIC; LH_OVERLAY_PURE; LH_OVERLAY_QUIET;
     LH_OVERLAY_EARLIER; LH_OVERLAY_LATER; LH_HIDDEN_NAME;
     LH_PUBLIC_RESTRICT; LH_OVERLAY_OLDER; LH_OVERLAY_MATCH;
     LH_JOINT_OVERLAYS; LH_COMPARISON_PAIR; LH_OBSERVER_BLOCK;
     LH_OBSERVED_TARGET; LH_WATCHED_ORIGINS] in
  if List.length results <> 23 || List.length (List.sort_uniq compare results) <> 23
  then failwith "stage 14 watched_origins inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 watched_origins result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ORIGIN_SETUP" LH_ORIGIN_SETUP
    `!k:num->A->bool raw next limit xs a ys m r cap fs ks hits wide vs packs out q roots bundles zs d
       gs us qs ks0 hits0 wide0 vs0 packs0 q0 roots0 bundles0 x f i z g N J G K H label.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let r0 = lh_select_levels old a (MAP (lh_leval r) us) and n = LENGTH us in
    let c = lh_select_cap old a and pars = lh_pars (HD gs) in
    let u0 = lh_comparison_table k y old n r0 c gs wide0 pars (lh_height (HD gs)) vs0 ks0 q0 in
    let exp0 = APPEND old (lh_permit r0 (lh_headers n wide0)) in
    let B = lh_catalogue_prefix e wide vs i and names = lh_call_mask l fs (lh_name f) in
    lh_prefix_ready k raw handler limit l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ MEM (lh_nested gs us qs) ks /\
    FST a = lh_inductives n gs ks0 hits0 wide0 vs0 packs0 /\
    list_of_seq r0 n = MAP (lh_leval r) us /\
    lh_install old n r0 c gs ks0 hits0 wide0 vs0 packs0 (APPEND old (FST (SND a))) /\
    lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_walk_fields k y r0 (\t. lh_star k) pars (MAP (lh_eval k v r d) qs) x /\
    (!i. i < LENGTH qs ==> lh_eval k v r d (lh_feed lh_var qs i) = x i) /\
    MEM f gs /\ i < LENGTH wide /\ ~(i < LENGTH fs) /\ ~lh_from_args names (lh_feed lh_var qs) B /\
    lh_agrees (lh_vocab exp0) u0 z /\
    lh_joint_watch k z u x r d old n r0 c gs wide0 e m cap fs ks wide q B i g N J G K H label
    ==> lh_origin_tables k z u x r d (lh_feed lh_var qs) (lh_actuals us)
         old n r0 c gs hits0 wide0 vs0 q0 e m cap fs hits wide vs q names i g N J G K H label`;
  lh_check "LH_GHOST_EXTENSION" LH_GHOST_EXTENSION
    `!v:lh_symbol->A list->A e a.
    let g = lh_spare e in
    let z = lh_ghost_value v g a in
    lh_prepared e ==> ~lh_named e g /\ lh_agrees (lh_vocab e) v z /\ z (lh_global g []) [] = a`;
  lh_check "LH_OVERLAY_PUBLIC" LH_OVERLAY_PUBLIC
    `!P:lh_symbol->A lh_note->bool wide c ns note e.
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_prepared e /\ lh_fresh e (lh_names wide) /\ ~lh_named e c
    ==> (!z. z IN lh_vocab e ==> G z = P z) /\
        (!f ms. lh_named e f ==> G (lh_global f ms) = P (lh_global f ms))`;
  lh_check "LH_OVERLAY_PURE" LH_OVERLAY_PURE
    `!P:lh_symbol->A lh_note->bool wide c ns note.
    let G = lh_overlay P wide (lh_global c ns) note in
    (!z. lh_pure (P z)) ==>
       (!j ms. ~(j = c) ==> lh_pure (G (lh_global j ms))) /\
       (!bs. lh_pure (G (lh_bytes bs)))`;
  lh_check "LH_OVERLAY_QUIET" LH_OVERLAY_QUIET
    `!P:lh_symbol->A lh_note->bool wide c ns note f ms.
    MEM f (MAP lh_name wide) /\ ~(f = c)
    ==> lh_overlay P wide (lh_global c ns) note (lh_global f ms) = {}`;
  lh_check "LH_OVERLAY_EARLIER" LH_OVERLAY_EARLIER
    `!P:lh_symbol->A lh_note->bool old n r wide g note.
    let exp = APPEND old (lh_permit r (lh_headers n wide)) in
    let G = lh_overlay P wide (lh_global g []) note in
    ~lh_named exp g ==>
    !f ns. MEM f (MAP lh_name wide) ==> G (lh_global f ns) = {}`;
  lh_check "LH_OVERLAY_LATER" LH_OVERLAY_LATER
    `!P:lh_symbol->A lh_note->bool e wide i ns note.
    let H = lh_overlay P wide (lh_global (lh_name (EL i wide)) ns) note in
    lh_fresh e (lh_names wide) /\ i < LENGTH wide ==>
    !j ms. j < LENGTH wide /\ ~(j = i) ==> H (lh_global (lh_name (EL j wide)) ms) = {}`;
  lh_check "LH_HIDDEN_NAME" LH_HIDDEN_NAME
    `!e m fs ps ks hits wide q roots bundles i.
    lh_renaming e m fs ps ks hits wide q roots bundles /\ i < LENGTH wide /\ ~(i < LENGTH fs)
    ==> MEM (lh_name (EL i wide)) (MAP FST (lh_concat_map (lh_sibling_list q) ks))`;
  lh_check "LH_PUBLIC_RESTRICT" LH_PUBLIC_RESTRICT
    `!e old P:lh_symbol->A lh_note->bool.
    lh_public_notes e P /\ lh_includes old e ==> lh_public_notes old P`;
  lh_check "LH_OVERLAY_OLDER" LH_OVERLAY_OLDER
    `!P:lh_symbol->A lh_note->bool wide c ns note e.
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_prepared e /\ lh_indexed e /\ lh_fresh e (lh_names wide) /\ ~lh_named e c /\ lh_public_notes e P
    ==> !f fs ms. lh_older e f fs ==> G (lh_global f ms) = {}`;
  lh_check "LH_OVERLAY_MATCH" LH_OVERLAY_MATCH
    `!P:lh_symbol->A lh_note->bool old n r0 gs wide0 g note0 e wide i ns note.
    let exp = APPEND old (lh_permit r0 (lh_headers n wide0)) in
    let G = lh_overlay P wide0 (lh_global g []) note0 in
    let H = lh_overlay P wide (lh_global (lh_name (EL i wide)) ns) note in
    lh_prepared old /\ lh_prepared e /\ lh_indexed e /\
    lh_fresh old (lh_names wide0) /\ lh_fresh e (lh_names wide) /\
    (!c. MEM c (MAP lh_name gs) ==> MEM c (MAP lh_name wide0)) /\
    lh_includes old e /\ (?nr. MEM (lh_block n gs nr) e) /\
    ~lh_named exp g /\ i < LENGTH wide /\ lh_public_notes e P
    ==> !z. z IN lh_vocab (APPEND old (lh_permit r0 (lh_headers n gs))) ==> G z = H z`;
  lh_check "LH_JOINT_OVERLAYS" LH_JOINT_OVERLAYS
    `!k:num->A->bool z u x r d old n r0 c gs ks0 hits0 wide0 q0 roots0 bundles0
     e m cap fs ks hits wide q roots bundles B i g N J P label.
    let pars = lh_pars (HD gs) and ps = lh_pars (HD fs) in
    let exp0 = APPEND old (lh_permit r0 (lh_headers n wide0)) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let key = lh_global (lh_name (EL i wide)) (list_of_seq r m) in
    let count = LENGTH (lh_indices (EL i wide)) in
    let G = lh_overlay P wide0 (lh_global g [])
              (lh_marker k N (label i) [] (z (lh_global g []) []) count) in
    let H = lh_overlay P wide key (lh_header_mark k N (label i) (u key []) count (LENGTH ps)) in
    lh_prepared old /\ lh_indexed old /\ lh_prepared e /\ lh_indexed e /\
    lh_fresh old (lh_names wide0) /\ lh_fresh e (lh_names wide) /\
    lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_includes old e /\ (?nr. MEM (lh_block n gs nr) e) /\
    ~lh_named exp0 g /\ z (lh_global g []) [] = lh_eval k u r d B /\
    i < LENGTH wide /\ ~(i < LENGTH fs) /\ lh_public_notes e P /\
    lh_earlier_observer k z old n r0 c N J G wide0 pars x g /\
    lh_selected_scope k u exp m r cap wide ps N J H label i
    ==> lh_joint_watch k z u x r d old n r0 c gs wide0 e m cap fs ks wide q B i g N J G J H label`;
  lh_check "LH_COMPARISON_PAIR" LH_COMPARISON_PAIR
    `!k:num->A->bool u0 u x r d old n r0 c gs ks0 hits0 wide0 q0 roots0 bundles0
     e m cap fs ks hits wide q roots bundles B i.
    let pars = lh_pars (HD gs) and ps = lh_pars (HD fs) in
    let exp0 = APPEND old (lh_permit r0 (lh_headers n wide0)) in
    lh_prepared old /\ lh_indexed old /\ lh_prepared e /\ lh_indexed e /\
    lh_fresh old (lh_names wide0) /\ lh_fresh e (lh_names wide) /\
    lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_includes old e /\ (?nr. MEM (lh_block n gs nr) e) /\
    lh_prepared exp0 /\ i < LENGTH wide /\ ~(i < LENGTH fs) /\
    lh_comparison_watches k u0 u x r d old n r0 c gs wide0 e m cap fs wide B i
    ==> ?z g N J G K H label.
         lh_agrees (lh_vocab exp0) u0 z /\
         lh_joint_watch k z u x r d old n r0 c gs wide0 e m cap fs ks wide q B i g N J G K H label`;
  lh_check "LH_OBSERVER_BLOCK" LH_OBSERVER_BLOCK
    `!old m r cap fs ks hits wide vs packs out e.
     lh_install old m r cap fs ks hits wide vs packs out /\ lh_includes out e
     ==> lh_includes old e /\ (?nr. MEM (lh_block m fs nr) e)`;
  lh_check "LH_OBSERVED_TARGET" LH_OBSERVED_TARGET
    `!k:num->A->bool raw next limit xs a ys m r cap fs ks hits wide vs packs out q roots bundles zs d
       gs us qs ks0 hits0 wide0 vs0 packs0 q0 roots0 bundles0 x f i.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let r0 = lh_select_levels old a (MAP (lh_leval r) us) and n = LENGTH us in
    let c = lh_select_cap old a and pars = lh_pars (HD gs) in
    let u0 = lh_comparison_table k y old n r0 c gs wide0 pars (lh_height (HD gs)) vs0 ks0 q0 in
    let exp0 = APPEND old (lh_permit r0 (lh_headers n wide0)) in
    let B = lh_catalogue_prefix e wide vs i and names = lh_call_mask l fs (lh_name f) in
    lh_prefix_ready k raw handler limit l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ MEM (lh_nested gs us qs) ks /\
    FST a = lh_inductives n gs ks0 hits0 wide0 vs0 packs0 /\
    list_of_seq r0 n = MAP (lh_leval r) us /\
    lh_install old n r0 c gs ks0 hits0 wide0 vs0 packs0 (APPEND old (FST (SND a))) /\
    lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_walk_fields k y r0 (\t. lh_star k) pars (MAP (lh_eval k v r d) qs) x /\
    (!i. i < LENGTH qs ==> lh_eval k v r d (lh_feed lh_var qs i) = x i) /\
    MEM f gs /\ i < LENGTH wide /\ ~(i < LENGTH fs) /\ ~lh_from_args names (lh_feed lh_var qs) B /\
    lh_comparison_watches k u0 u x r d old n r0 c gs wide0 e m cap fs wide B i
    ==> ?z g N J G K H label.
       lh_agrees (lh_vocab exp0) u0 z /\
       lh_origin_tables k z u x r d (lh_feed lh_var qs) (lh_actuals us)
         old n r0 c gs hits0 wide0 vs0 q0 e m cap fs hits wide vs q names i g N J G K H label`;
  lh_check "LH_WATCHED_ORIGINS" LH_WATCHED_ORIGINS
    `!k:num->A->bool raw next limit l m r cap fs ks hits wide vs packs out q roots bundles zs d.
    let e = lh_record_run [] l and w = lh_prefix_table k raw (lh_with_roots k next) l in
    let ps = lh_pars (HD fs) in
    lh_prefix_ready k raw (lh_with_roots k next) limit l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\
    lh_watched_block k raw next l m r cap fs ks hits wide vs q d
    ==> lh_observed_block k raw next l m r cap fs ks hits wide vs q d`;;
