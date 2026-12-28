(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PROJECTION_TAG; LH_BUILDER_NOTES; LH_PROJECTION_CALLS;
     LH_PAINTED_ASKS; LH_PAINTED_PREFIX; LH_PAINTED_SLOTS;
     LH_POSITION_VECTOR; LH_PAINTED_BUILD; LH_SPLIT_PAINT;
     LH_PAINTED_CALL; LH_SINGLE_NOT_NUMERIC; LH_SINGLE_UNMASKED;
     LH_PROJECTION_TAG_AT; LH_BUILDER_OVERLAY; LH_HISTORY_PROJECTION_CALLS;
     LH_PAINT_IDENTICAL; LH_PROJECTED_RECORD; LH_OBS_PROJECTION_TABLE;
     LH_MARKED_PROJECTION; LH_HEADER_STATIC; LH_SCOPE_NODES;
     LH_SCOPE_PROJECTIONS] in
  if List.length results <> 22 || List.length (List.sort_uniq compare results) <> 22
  then failwith "stage 14 marked_projection inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 marked_projection result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PAINTED_ASKS" LH_PAINTED_ASKS
    `!xs ys k:num->A->bool w e m r cap ctx N J G d h p f a b q u base P g n.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ctx d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_spine r cap p ctx f a xs b /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    ALL2 (lh_painted P g n) xs ys /\ E u = E f /\ R u = lh_mask N (E f) q
    ==> R (lh_apps u ys) = lh_mask N (E (lh_apps f xs)) (lh_asks (MAP E xs) (MAP R ys) q)`;
  lh_check "LH_PAINTED_PREFIX" LH_PAINTED_PREFIX
    `!k:num->A->bool w e m r cap ctx N J G d h p c us xs b ys base P g n.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ctx d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_prefix e m r cap p ctx c us xs b /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    ALL2 (lh_painted P g n) xs ys
    ==> R (lh_call c us ys) = lh_mask N (E (lh_call c us xs))
          (lh_asks (MAP E xs) (MAP R ys) (G (lh_global c (MAP (lh_leval r) us))))`;
  lh_check "LH_PAINTED_SLOTS" LH_PAINTED_SLOTS
    `!xs ys k:num->A->bool w r N J G d h base P g n.
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\ ALL2 (lh_painted P g n) xs ys
    ==> ALL2 (lh_admissible N) (MAP (lh_eval k w r d) xs)
          (MAP (lh_notes k w r N J G d h) ys)`;
  lh_check "LH_POSITION_VECTOR" LH_POSITION_VECTOR
    `!R:lh_term->A lh_note->bool ys.
    lh_slot_vector (MAP R ys) = lh_vector_notes R ys`;
  lh_check "LH_PAINTED_BUILD" LH_PAINTED_BUILD
    `!k:num->A->bool w e m r cap ctx N J G d h p c us ps xs b qs ys base P g n f.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    let z = lh_call (lh_cname c) us (APPEND ps xs) in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ctx d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\
    lh_prefix e m r cap p ctx (lh_cname c) us (APPEND ps xs) b /\
    LENGTH ps = LENGTH (lh_pars f) /\ LENGTH xs = LENGTH (lh_fields c) /\
    G (lh_global (lh_cname c) (MAP (lh_leval r) us)) = lh_ctor_instruction N (lh_cname c) f c G /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\
    ALL2 (lh_painted P g n) ps qs /\ ALL2 (lh_painted P g n) xs ys
    ==> R (lh_call (lh_cname c) us (APPEND qs ys)) =
        lh_mask N (E z) (lh_build_notes (lh_cname c) (MAP E xs) (lh_vector_notes R ys))`;
  lh_check "LH_SPLIT_PAINT" LH_SPLIT_PAINT
    `!xs zs ys P g n. ALL2 (lh_painted P g n) (APPEND xs ys) zs
    ==> ?as0 bs. zs = APPEND as0 bs /\ ALL2 (lh_painted P g n) xs as0 /\ ALL2 (lh_painted P g n) ys bs`;
  lh_check "LH_PAINTED_CALL" LH_PAINTED_CALL
    `!e P g n c us xs t.
    lh_inert_cuts e P /\ lh_named e c /\ lh_painted P g n (lh_call c us xs) t
    ==> ?ys. ALL2 (lh_painted P g n) xs ys /\ t = lh_call c us ys`;
  lh_check "LH_SINGLE_NOT_NUMERIC" LH_SINGLE_NOT_NUMERIC
    `!l cap f c.
     let e = lh_record_run [] l in
     lh_program lh_catalog cap [] l /\ lh_listed e f /\ lh_ctors f = [c]
     ==> ~lh_numeric_owner e (lh_name f)`;
  lh_check "LH_SINGLE_UNMASKED" LH_SINGLE_UNMASKED
    `!k:num->A->bool raw next limit l f c z xs.
    let e = lh_record_run [] l and w = lh_prefix_table k raw (lh_with_roots k next) l in
    lh_prefix_ready k raw (lh_with_roots k next) limit l /\
    lh_listed e f /\ lh_ctors f = [c] /\
    (z = lh_star k \/ lh_public_node k z (lh_name f) 0 xs)
    ==> ~lh_role_mask k w e z`;
  lh_check "LH_PROJECTION_TAG_AT" LH_PROJECTION_TAG_AT
    `!e a c. lh_register e /\ lh_listed e a /\ lh_ctors a = [c]
    ==> lh_projection_tag e (lh_name a) = lh_cname c`;
  lh_check "LH_BUILDER_OVERLAY" LH_BUILDER_OVERLAY
    `!e old wide P:lh_symbol->A lh_note->bool N c ns note.
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_includes old e /\ lh_prepared old /\ lh_indexed old /\
    lh_fresh old (lh_names wide) /\ ~lh_named old c /\ lh_builder_notes e N P
    ==> lh_builder_notes old N G`;
  lh_check "LH_HISTORY_PROJECTION_CALLS" LH_HISTORY_PROJECTION_CALLS
    `!k:num->A->bool raw next limit l w old e m r cap G.
    let public = lh_record_run [] l and handler = lh_with_roots k next in
    let N = lh_role_mask k (lh_prefix_table k raw handler l) public in
    lh_prefix_ready k raw handler limit l /\ lh_includes old public /\ lh_indexed old /\
    lh_static old e /\ lh_realization k w e m r cap /\
    lh_installed_nodes k w old e m r cap /\ lh_builder_notes old N G
    ==> lh_projection_calls k w old e m r cap N (lh_projection_tag public) G`;
  lh_check "LH_PAINT_IDENTICAL" LH_PAINT_IDENTICAL
    `!xs P g n. ALL2 (lh_painted P g n) xs xs`;
  lh_check "LH_PROJECTED_RECORD" LH_PROJECTED_RECORD
    `!k:num->A->bool w old e m r cap ctx N J G d h base P g n p f us a c ps xs b qs ys.
    let R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ctx d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_projection_calls k w old e m r cap N J G /\
    lh_single e m r cap f us a c /\ LENGTH ps = LENGTH (lh_pars a) /\
    LENGTH xs = LENGTH (lh_fields c) /\
    lh_prefix e m r cap p ctx (lh_cname c) us (APPEND ps xs) b /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\
    ALL2 (lh_painted P g n) ps qs /\ ALL2 (lh_painted P g n) xs ys
    ==> R (lh_call (lh_cname c) us (APPEND qs ys)) =
        lh_build_notes (J f) (MAP (lh_eval k w r d) xs) (lh_vector_notes R ys)`;
  lh_check "LH_OBS_PROJECTION_TABLE" LH_OBS_PROJECTION_TABLE
    `!k:num->A->bool w old e m r cap ctx N J G d h p x y t.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ctx d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!i. lh_admissible N (d i) (h i)) /\ lh_projection_calls k w old e m r cap N J G /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_proj_beta e m r cap p ctx x y t
    ==> lh_proj_table J (lh_eval k w r d) (lh_notes k w r N J G d h) x y`;
  lh_check "LH_MARKED_PROJECTION" LH_MARKED_PROJECTION
    `!k:num->A->bool w old e m r cap ctx N J G d h base P g n p x y t.
    lh_watch k w e m r cap ctx N J G d h /\ (!z. p z ==> lh_derives e m r cap z) /\
    p (lh_eq ctx x y t) /\ lh_proj_beta e m r cap p ctx x y t /\
    lh_projection_calls k w old e m r cap N J G /\ lh_inert_cuts old P /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) [])
    ==> lh_marked_step k w r N J G d h P g n x y`;
  lh_check "LH_HEADER_STATIC" LH_HEADER_STATIC
    `!old m r wide. lh_fresh old (lh_names wide)
    ==> lh_static old (APPEND old (lh_permit r (lh_headers m wide)))`;
  lh_check "LH_SCOPE_NODES" LH_SCOPE_NODES
    `!k:num->A->bool y w old e m r cap.
    lh_prepared old /\ lh_indexed old /\ lh_static old e /\
    lh_ctor_data k y old /\ lh_agrees (lh_vocab old) y w
    ==> lh_installed_nodes k w old e m r cap`;
  lh_check "LH_SCOPE_PROJECTIONS" LH_SCOPE_PROJECTIONS
    `!k:num->A->bool raw next limit l y w old m r cap wide P c ns note.
    let public = lh_record_run [] l and handler = lh_with_roots k next in
    let N = lh_role_mask k (lh_prefix_table k raw handler l) public in
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_prefix_ready k raw handler limit l /\ lh_includes old public /\
    lh_prepared old /\ lh_indexed old /\ lh_fresh old (lh_names wide) /\ ~lh_named old c /\
    lh_ctor_data k y old /\ lh_agrees (lh_vocab old) y w /\ lh_live k e w /\
    lh_builder_notes public N P
    ==> lh_projection_calls k w old e m r cap N (lh_projection_tag public) G`;;
