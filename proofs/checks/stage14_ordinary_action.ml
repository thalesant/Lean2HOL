(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PRODUCT_UNMASKED; LH_SPINE_HEAD_UNMASKED; LH_CLEAR_SPINE_IFF;
     LH_SPINE_ASKS; LH_PREFIX_ASKS; LH_IOTA_VALUE;
     LH_SLOT_ADMISSIBLE; LH_PREFIX_BUILD; LH_ORDINARY_ASKS;
     LH_ORDINARY_PEER_RESULT; LH_ORDINARY_ACTION] in
  if List.length results <> 11 || List.length (List.sort_uniq compare results) <> 11
  then failwith "stage 14 ordinary_action inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 ordinary_action result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PRODUCT_UNMASKED" LH_PRODUCT_UNMASKED
    `!k:num->A->bool i j a b z N.
    oc_sizes k /\ lh_typed k i j a b /\ z IN lh_el k (lh_pi k a b) /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7)
    ==> ~N z`;
  lh_check "LH_SPINE_HEAD_UNMASKED" LH_SPINE_HEAD_UNMASKED
    `!k:num->A->bool w e m r cap g N d p f a b.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\
    lh_pi_prem r cap p g a b /\ lh_has p g f (lh_pi_tm a b)
    ==> ~N (lh_eval k w r d f)`;
  lh_check "LH_CLEAR_SPINE_IFF" LH_CLEAR_SPINE_IFF
    `!xs k:num->A->bool w e m r cap g N d p f a b.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_spine r cap p g f a xs b ==>
    (lh_clear N (lh_eval k w r d) f xs <=> ~N (lh_eval k w r d (lh_apps f xs)))`;
  lh_check "LH_SPINE_ASKS" LH_SPINE_ASKS
    `!xs k:num->A->bool w e m r cap g N J G d h p f a b q.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_spine r cap p g f a xs b /\
    R f = lh_mask N (E f) q ==>
    R (lh_apps f xs) = lh_mask N (E (lh_apps f xs)) (lh_asks (MAP E xs) (MAP R xs) q)`;
  lh_check "LH_PREFIX_ASKS" LH_PREFIX_ASKS
    `!k:num->A->bool w e m r cap g N J G d h p c us xs b.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_prefix e m r cap p g c us xs b ==>
    R (lh_call c us xs) = lh_mask N (E (lh_call c us xs))
      (lh_asks (MAP E xs) (MAP R xs) (G (lh_global c (MAP (lh_leval r) us))))`;
  lh_check "LH_IOTA_VALUE" LH_IOTA_VALUE
    `!k:num->A->bool w e m r cap g d p x y t.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_iota e m r cap p g x y t
    ==> lh_eval k w r d x = lh_eval k w r d y`;
  lh_check "LH_SLOT_ADMISSIBLE" LH_SLOT_ADMISSIBLE
    `!xs k:num->A->bool w r N J G d h.
    (!i. lh_admissible N (d i) (h i)) ==>
    ALL2 (lh_admissible N) (MAP (lh_eval k w r d) xs)
      (MAP (lh_notes k w r N J G d h) xs)`;
  lh_check "LH_PREFIX_BUILD" LH_PREFIX_BUILD
    `!k:num->A->bool w e m r cap g N J G d h p c us ps xs b.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ (!i. lh_admissible N (d i) (h i)) /\
    lh_prefix e m r cap p g c us (APPEND ps xs) b /\
    G (lh_global c (MAP (lh_leval r) us)) =
      lh_curry_notes N (lh_slot_build c (LENGTH ps)) [] (\i. {}) (LENGTH (APPEND ps xs))
    ==> let z = lh_call c us (APPEND ps xs) in
        R z = lh_mask N (E z) (lh_build_notes c (MAP E xs) (lh_vector_notes R xs))`;
  lh_check "LH_ORDINARY_ASKS" LH_ORDINARY_ASKS
    `!k:num->A->bool w r N J G d h u l bound n v vs peers rows i z j us args ix a xs s.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    let t = lh_row_body (lh_formals n) vs peers z in
    let major = lh_build_notes (lh_cname (lh_row_ctor vs z)) xs s in
    lh_program lh_catalog bound [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ lh_row_at vs i z j /\
    LENGTH args = lh_pcount vs + lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs))) /\
    lh_scope (LENGTH args + LENGTH xs) t /\
    (!i. lh_admissible N (d i) (h i)) /\ lh_admissible N a major ==>
    lh_asks (APPEND (MAP E args) (APPEND (MAP E ix) [a]))
      (APPEND (MAP R args) (APPEND (MAP R ix) [major]))
      (lh_ordinary_entry k w N J G u n vs peers i (MAP (lh_leval r) us)) =
    lh_peer_program k w r N J G d h args (lh_actuals us) n vs peers z xs s`;
  lh_check "LH_ORDINARY_PEER_RESULT" LH_ORDINARY_PEER_RESULT
    `!k:num->A->bool w e m r cap g N J G d h p u l bound n v vs peers rows i z j
    us args ix a xs s b.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    let ys = APPEND args (APPEND ix [a]) in
    let x = lh_call (EL i peers) us ys in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ (!i. lh_admissible N (d i) (h i)) /\
    lh_program lh_catalog bound [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ lh_row_at vs i z j /\
    LENGTH args = lh_pcount vs + lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs))) /\
    lh_scope (LENGTH args + LENGTH xs) (lh_row_body (lh_formals n) vs peers z) /\
    lh_prefix e m r cap p g (EL i peers) us ys b /\
    G (lh_global (EL i peers) (MAP (lh_leval r) us)) =
       lh_ordinary_entry k w N J G u n vs peers i (MAP (lh_leval r) us) /\
    R a = lh_build_notes (lh_cname (lh_row_ctor vs z)) xs s ==>
    R x = lh_mask N (E x)
      (lh_peer_program k w r N J G d h args (lh_actuals us) n vs peers z xs s)`;
  lh_check "LH_ORDINARY_ACTION" LH_ORDINARY_ACTION
    `!k:num->A->bool w e m r cap g N J G d h p u l bound x y t n v vs peers rows
    i z j us ps ls js a view c subst levels qs xs a' carrier ra ca b out.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ (!i. lh_admissible N (d i) (h i)) /\
    lh_program lh_catalog bound [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\
    lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs z)))
       (lh_row_body (lh_formals n) vs peers z) /\
    lh_site e m r cap p g x y t n v vs peers rows i z j us ps ls js a view c
       subst levels qs xs a' carrier ra ca b out /\
    a = a' /\ ~N (E a) /\
    G (lh_global (lh_cname c) (MAP (lh_leval r) levels)) =
      lh_curry_notes N (lh_slot_build (lh_cname c) (LENGTH qs)) []
        (\i. {}) (LENGTH (APPEND qs xs)) /\
    G (lh_global (EL i peers) (MAP (lh_leval r) us)) =
       lh_ordinary_entry k w N J G u n vs peers i (MAP (lh_leval r) us)
    ==> lh_action e m r cap p g vs view c (lh_row_shapes vs z) levels qs xs a a' carrier
           N E R (lh_peer_program k w r N J G d h (APPEND ps ls) subst n vs peers z) (R x)`;;
