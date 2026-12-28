(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_MAJOR_SLOTS; LH_SLOT_RESPONSES; LH_SITE_RESPONSES;
     LH_EMPTY_SLOTS; LH_DIRECT_ROW_STACK; LH_POLICY_RESPONSE;
     LH_MODE_RESPONSE; LH_LOCATE_CONTRIBUTION; LH_GROUP_TX;
     LH_RECORD_GROUP; LH_SUPPLIED_ROW_READS; LH_CALL_ROW_READS;
     LH_TRANSFER_ROW_NOTES; LH_HISTORY_SLOT_RESPONSES; LH_POSITION_OPEN;
     LH_POSITION_RESPONSE; LH_ROW_CTOR_INSTRUCTION; LH_PAINTED_PROJECTIONS;
     LH_REBUILT_SLOTS; LH_PAINT_MAJOR; LH_PAINTED_SPINE;
     LH_ROW_MASK_FIELDS; LH_HISTORY_SITE_RESPONSES; LH_MARKED_SITE;
     LH_MARKED_RECURSOR; LH_PLAIN_RECURSOR; LH_RESPONSE_ACTION;
     LH_RESPONSE_PEERS; LH_RESIDUAL_ACTIONS] in
  if List.length results <> 29 || List.length (List.sort_uniq compare results) <> 29
  then failwith "stage 14 recursor_responses inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 recursor_responses result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_EMPTY_SLOTS" LH_EMPTY_SLOTS
    `!N:A->bool xs us. ALL N xs /\ ALL2 (lh_admissible N) xs us
    ==> lh_slot_vector us = {}`;
  lh_check "LH_DIRECT_ROW_STACK" LH_DIRECT_ROW_STACK
    `!k:num->A->bool u r N J P d vs i us args obs ix ev a s project j fields row t xs fd.
    LENGTH args = lh_pcount vs + lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs))) /\
    ALL2 (lh_admissible N) args obs /\ ALL2 (lh_admissible N) ix ev /\
    lh_admissible N a s /\ row a = t /\ fields a = xs /\ lh_direct_records N project j xs s = fd
    ==> lh_asks (APPEND args (APPEND ix [a])) (APPEND obs (APPEND ev [s]))
      (lh_direct_entry k u N J P d (MAP (lh_leval r) us)
        (lh_pcount vs + lh_width vs + (LENGTH (lh_indices (lh_spec (EL i vs))) + 1))
        (LENGTH (lh_indices (lh_spec (EL i vs)))) project j fields row) =
      lh_row_notes k u r N J P (lh_row_values (lh_row_values d args))
        (lh_row_values (\i. {}) obs) (lh_inst (lh_actuals us) t) xs fd`;
  lh_check "LH_POLICY_RESPONSE" LH_POLICY_RESPONSE
    `!k:num->A->bool u r N J P d l bound n v vs peers rows i z j us args obs ix ev a s xs fd.
    let public = lh_record_run [] l in
    let view = EL i vs and c = lh_row_ctor vs z in
    let f = lh_name (lh_owner view) in
    oc_sizes k /\ lh_program lh_catalog bound [] l /\
    MEM (lh_group n v vs peers rows) public /\ lh_row_at vs i z j /\
    LENGTH args = lh_pcount vs + lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec view)) /\
    ALL2 (lh_admissible N) args obs /\ ALL2 (lh_admissible N) ix ev /\
    lh_admissible N a s /\
    (if lh_k_guard vs view c then xs = [] /\ fd = {}
     else if lh_structure_mode public vs i (MAP (lh_leval r) us) then
       lh_project_values u f (LENGTH (lh_fields c)) a = xs /\
       lh_direct_records N T (J f) xs s = fd
     else if lh_numeric_owner public f then lh_public_node k a f j xs /\ fd = {}
     else s = lh_build_notes (lh_cname c) xs fd)
    ==> lh_asks (APPEND args (APPEND ix [a])) (APPEND obs (APPEND ev [s]))
      (lh_group_instruction k u N J d (lh_public_policy k u public J)
         n v vs peers i (MAP (lh_leval r) us) P) =
      lh_row_notes k u r N J P (lh_row_values (lh_row_values d args))
        (lh_row_values (\i. {}) obs)
        (lh_inst (lh_actuals us) (lh_row_body (lh_formals n) vs peers z)) xs fd`;
  lh_check "LH_MODE_RESPONSE" LH_MODE_RESPONSE
    `!k:num->A->bool u r P l bound n v vs peers rows i z j us args obs ix ev
    w e m cap p g d a view c levels qs xs a' carrier s fs.
    let public = lh_record_run [] l and E = lh_eval k w r d in
    let N = lh_role_mask k u public and J = lh_projection_tag public in
    oc_sizes k /\ lh_program lh_catalog bound [] l /\
    MEM (lh_group n v vs peers rows) public /\ lh_row_at vs i z j /\
    view = EL i vs /\ c = lh_row_ctor vs z /\
    lh_row_modes k u public w e m r cap p g d vs i z j us a view c levels qs xs a' carrier /\
    LENGTH args = lh_pcount vs + lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec view)) /\
    ALL2 (lh_admissible N) args obs /\ ALL2 (lh_admissible N) ix ev /\
    lh_admissible N (E a) s /\ ALL2 (lh_admissible N) (MAP E xs) fs /\
    lh_major_slots N J vs view c a a' (E a) (MAP E xs) s fs
    ==> lh_asks (APPEND args (APPEND ix [E a])) (APPEND obs (APPEND ev [s]))
      (lh_public_instructions k u public n v vs peers i (MAP (lh_leval r) us) P) =
      lh_row_notes k u r N J P (lh_row_values (lh_row_values (\i. lh_star k) args))
        (lh_row_values (\i. {}) obs)
        (lh_inst (lh_actuals us) (lh_row_body (lh_formals n) vs peers z))
        (MAP E xs) (lh_slot_vector fs)`;
  lh_check "LH_LOCATE_CONTRIBUTION" LH_LOCATE_CONTRIBUTION
    `!l e t.
    MEM t (lh_record_run e l)
    ==> MEM t e \/
        ?xs a ys. l = APPEND xs (CONS a ys) /\ MEM t (lh_contribution a)`;
  lh_check "LH_GROUP_TX" LH_GROUP_TX
    `!tx e s cap items n v vs peers rows.
    lh_transaction lh_catalog e s cap tx (APPEND e items) /\
    MEM (lh_group n v vs peers rows) items ==>
    ?m fs ks hits wide packs tys rs.
      tx = lh_inductives m fs ks hits wide vs packs /\ MEM (lh_peers n v peers tys rs) packs`;
  lh_check "LH_RECORD_GROUP" LH_RECORD_GROUP
    `!bound e a n v vs peers rows.
    lh_step_check lh_catalog bound e a /\ MEM (lh_group n v vs peers rows) (lh_contribution a)
    ==> ?m fs ks hits wide packs tys rs.
      FST a = lh_inductives m fs ks hits wide vs packs /\ MEM (lh_peers n v peers tys rs) packs`;
  lh_check "LH_SUPPLIED_ROW_READS" LH_SUPPLIED_ROW_READS
    `!k:num->A->bool w earlier bound m r cap d n v vs peers bodies i us ps ls js x t z.
    let old = lh_record_run [] earlier and row = lh_row_body (lh_formals n) vs peers z in
    lh_program lh_catalog bound [] earlier /\ ~MEM lh_templates old /\
    lh_peer_at old m r cap n v vs peers bodies i us ps ls js /\
    lh_supplied_prefix k w old m r cap d (EL i peers) us (lh_recur_args ps ls js x) t /\
    z < LENGTH (lh_rows vs)
    ==> lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs z))) row /\
        lh_uscope n row /\ lh_reads (lh_vocab old) (lh_from_list (MAP (lh_leval r) us)) row`;
  lh_check "LH_CALL_ROW_READS" LH_CALL_ROW_READS
    `!k:num->A->bool w earlier bound e m r cap p g d n v vs peers rows i us ps ls js a out z.
    let old = lh_record_run [] earlier and row = lh_row_body (lh_formals n) vs peers z in
    lh_program lh_catalog bound [] earlier /\ lh_register old /\ lh_indexed old /\ lh_static old e /\
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\
    lh_peer_at e m r cap n v vs peers rows i us ps ls js /\
    lh_prefix e m r cap p g (EL i peers) us (lh_recur_args ps ls js a) out /\
    z < LENGTH (lh_rows vs)
    ==> lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs z))) row /\
        lh_uscope n row /\ lh_reads (lh_vocab old) (lh_from_list (MAP (lh_leval r) us)) row`;
  lh_check "LH_TRANSFER_ROW_NOTES" LH_TRANSFER_ROW_NOTES
    `!k:num->A->bool u w r us N J P G S row.
    lh_agrees S u w /\ (!z. z IN S ==> G z = P z) /\
    lh_reads S (lh_from_list (MAP (lh_leval r) us)) row
    ==> !d h xs fs.
      lh_row_notes k u r N J P d h (lh_inst (lh_actuals us) row) xs fs =
      lh_row_notes k w r N J G d h (lh_inst (lh_actuals us) row) xs fs`;
  lh_check "LH_HISTORY_SLOT_RESPONSES" LH_HISTORY_SLOT_RESPONSES
    `!k:num->A->bool raw next bound earlier later w e m r cap g d p x y t n v vs peers rows
    i z j us ps ls js a view c subst levels qs xs a' carrier ra ca b out P G.
    let l = APPEND earlier later and handler = lh_with_roots k next in
    let public = lh_record_run [] l and u = lh_prefix_table k raw handler l in
    let N = lh_role_mask k u public and J = lh_projection_tag public in
    lh_dispatch_tables k raw next bound earlier later w e /\ lh_fits k w r g d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\
    (!q. q IN lh_vocab (lh_record_run [] earlier) ==> G q = P q) /\
    G (lh_global (EL i peers) (MAP (lh_leval r) us)) =
      lh_public_instructions k u public n v vs peers i (MAP (lh_leval r) us) P /\
    lh_site e m r cap p g x y t n v vs peers rows i z j us ps ls js a view c
      subst levels qs xs a' carrier ra ca b out
    ==> lh_slot_responses k w r N J G (lh_eval k w r d) n vs peers i z us ps ls js a view c xs a'`;
  lh_check "LH_POSITION_OPEN" LH_POSITION_OPEN
    `!k:num->A->bool w r N J G d h base P g b args args' xs xs' s n vs peers z.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    let t = lh_row_body (lh_formals n) vs peers z in
    lh_shifted base b d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_scope (LENGTH args + LENGTH xs) t /\
    ALL2 (lh_painted P g b) args args' /\ ALL2 (lh_painted P g b) xs xs'
    ==> lh_painted P g b (lh_open_many (APPEND args xs) (lh_inst s t))
                         (lh_open_many (APPEND args' xs') (lh_inst s t)) /\
        lh_row_notes k w r N J G (lh_row_values (lh_row_values (\i. lh_star k) (MAP E args)))
          (lh_row_values (\i. {}) (MAP R args')) (lh_inst s t)
          (MAP E xs) (lh_slot_vector (MAP R xs')) =
        R (lh_open_many (APPEND args' xs') (lh_inst s t))`;
  lh_check "LH_POSITION_RESPONSE" LH_POSITION_RESPONSE
    `!k:num->A->bool w r N J G d h base P g b n vs peers i z us ps ls js a view c xs a'
    args' js' major fields.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h and args = APPEND ps ls in
    let t = lh_inst (lh_actuals us) (lh_row_body (lh_formals n) vs peers z) in
    lh_shifted base b d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    (!j. lh_admissible N (d j) (h j)) /\
    lh_slot_responses k w r N J G E n vs peers i z us ps ls js a view c xs a' /\
    ALL2 (lh_painted P g b) args args' /\ ALL2 (lh_painted P g b) js js' /\
    lh_painted P g b a major /\ ALL2 (lh_painted P g b) xs fields /\
    lh_major_slots N J vs view c a a' (E a) (MAP E xs) (R major) (MAP R fields)
    ==> lh_painted P g b (lh_open_many (APPEND args xs) t) (lh_open_many (APPEND args' fields) t) /\
        lh_asks (MAP E (lh_recur_args ps ls js a)) (MAP R (APPEND args' (APPEND js' [major])))
          (G (lh_global (EL i peers) (MAP (lh_leval r) us))) =
        R (lh_open_many (APPEND args' fields) t)`;
  lh_check "LH_ROW_CTOR_INSTRUCTION" LH_ROW_CTOR_INSTRUCTION
    `!earlier bound n v vs peers rows i z j N:A->bool G ns.
    let old = lh_record_run [] earlier and f = lh_owner (EL i vs) and c = lh_row_ctor vs z in
    lh_program lh_catalog bound [] earlier /\ MEM (lh_group n v vs peers rows) old /\
    lh_row_at vs i z j /\ lh_builder_notes old N G
    ==> G (lh_global (lh_cname c) ns) = lh_ctor_instruction N (lh_cname c) f c G`;
  lh_check "LH_PAINTED_PROJECTIONS" LH_PAINTED_PROJECTIONS
    `!P g n a u f j. lh_painted P g n a u
    ==> ALL2 (lh_painted P g n) (list_of_seq (\i. lh_proj_tm f i a) j)
                                (list_of_seq (\i. lh_proj_tm f i u) j)`;
  lh_check "LH_REBUILT_SLOTS" LH_REBUILT_SLOTS
    `!k:num->A->bool w r N J G d h base P g n a u f j.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    let xs = list_of_seq (\i. lh_proj_tm f i a) j in
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_painted P g n a u
    ==> ?ys. ALL2 (lh_painted P g n) xs ys /\
             lh_direct_records N T (J f) (MAP E xs) (R u) = lh_slot_vector (MAP R ys)`;
  lh_check "LH_PAINT_MAJOR" LH_PAINT_MAJOR
    `!k:num->A->bool w old e m r cap ctx N J G d h base P g n p vs view c shapes levels qs xs a a' carrier b u.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ctx d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_inert_cuts old P /\ lh_named old (lh_cname c) /\
    lh_prefix e m r cap p ctx (lh_cname c) levels (APPEND qs xs) b /\
    LENGTH qs = LENGTH (lh_pars (lh_owner view)) /\ LENGTH xs = LENGTH (lh_fields c) /\
    G (lh_global (lh_cname c) (MAP (lh_leval r) levels)) =
       lh_ctor_instruction N (lh_cname c) (lh_owner view) c G /\
    a' = lh_call (lh_cname c) levels (APPEND qs xs) /\
    lh_major_mode e m r cap p ctx vs view c shapes levels qs xs a a' carrier /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\ lh_painted P g n a u
    ==> ?ys. ALL2 (lh_painted P g n) xs ys /\
        lh_major_slots N J vs view c a a' (E a) (MAP E xs) (R u) (MAP R ys)`;
  lh_check "LH_PAINTED_SPINE" LH_PAINTED_SPINE
    `!old P g b c us ps ls js a u.
    lh_inert_cuts old P /\ lh_named old c /\
    lh_painted P g b (lh_call c us (lh_recur_args ps ls js a)) u
    ==> ?args ix major.
        u = lh_call c us (APPEND args (APPEND ix [major])) /\
        ALL2 (lh_painted P g b) (APPEND ps ls) args /\
        ALL2 (lh_painted P g b) js ix /\ lh_painted P g b a major /\
        ALL2 (lh_painted P g b) (lh_recur_args ps ls js a) (APPEND args (APPEND ix [major]))`;
  lh_check "LH_ROW_MASK_FIELDS" LH_ROW_MASK_FIELDS
    `!k:num->A->bool u public w e m r cap p g d vs i z j us a view c levels qs xs a' carrier.
    let N = lh_role_mask k u public and E = lh_eval k w r d in
    lh_row_modes k u public w e m r cap p g d vs i z j us a view c levels qs xs a' carrier
    ==> (N (E a') ==> ALL N (MAP E xs))`;
  lh_check "LH_HISTORY_SITE_RESPONSES" LH_HISTORY_SITE_RESPONSES
    `!k:num->A->bool raw next bound earlier later w e m r cap g d P G.
    let l = APPEND earlier later and handler = lh_with_roots k next in
    let public = lh_record_run [] l and u = lh_prefix_table k raw handler l in
    let N = lh_role_mask k u public and J = lh_projection_tag public in
    let old = lh_record_run [] earlier in
    lh_dispatch_tables k raw next bound earlier later w e /\ lh_fits k w r g d /\
    lh_builder_notes old N G /\ (!q. q IN lh_vocab old ==> G q = P q) /\
    (!n v vs peers rows i ns. MEM (lh_group n v vs peers rows) e /\ i < LENGTH peers
      ==> G (lh_global (EL i peers) ns) = lh_public_instructions k u public n v vs peers i ns P)
    ==> lh_site_responses k w old e m r cap g N J G d`;
  lh_check "LH_MARKED_SITE" LH_MARKED_SITE
    `!k:num->A->bool w old e m r cap ctx N J G d h base P g depth p x y t
    n v vs peers rows i z j us ps ls js a view c subst levels qs xs a' carrier ra ca b out.
    lh_site_responses k w old e m r cap ctx N J G d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\ (!i. lh_admissible N (d i) (h i)) /\
    lh_inert_cuts old P /\ lh_shifted base depth d /\
    (!q. P q ==> lh_eval k w r base q = w (lh_global g []) []) /\
    lh_site e m r cap p ctx x y t n v vs peers rows i z j us ps ls js a view c
      subst levels qs xs a' carrier ra ca b out
    ==> lh_marked_step k w r N J G d h P g depth x y`;
  lh_check "LH_MARKED_RECURSOR" LH_MARKED_RECURSOR
    `!k:num->A->bool w old e m r cap ctx N J G d h base P g depth p x y t.
    lh_site_responses k w old e m r cap ctx N J G d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\ (!i. lh_admissible N (d i) (h i)) /\
    lh_inert_cuts old P /\ lh_shifted base depth d /\
    (!q. P q ==> lh_eval k w r base q = w (lh_global g []) []) /\
    lh_iota e m r cap p ctx x y t
    ==> lh_marked_step k w r N J G d h P g depth x y`;
  lh_check "LH_PLAIN_RECURSOR" LH_PLAIN_RECURSOR
    `!k:num->A->bool w old e m r cap ctx N J G d h p x y t.
    lh_site_responses k w old e m r cap ctx N J G d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\ (!i. lh_admissible N (d i) (h i)) /\
    lh_iota e m r cap p ctx x y t
    ==> lh_notes k w r N J G d h x = lh_notes k w r N J G d h y`;
  lh_check "LH_RESPONSE_ACTION" LH_RESPONSE_ACTION
    `!e m r cap p g vs view c shapes levels qs xs a a' carrier N:A->bool E R B out.
    lh_major_mode e m r cap p g vs view c shapes levels qs xs a a' carrier /\
    LENGTH xs = LENGTH (lh_fields c) /\
    R a' = lh_mask N (E a') (lh_build_notes (lh_cname c) (MAP E xs) (lh_vector_notes R xs)) /\
    (N (E a') ==> ALL N (MAP E xs)) /\ ALL2 (lh_admissible N) (MAP E xs) (MAP R xs) /\
    lh_flow (B (MAP E xs)) /\ out = B (MAP E xs) (lh_vector_notes R xs)
    ==> lh_action e m r cap p g vs view c shapes levels qs xs a a' carrier N E R B out`;
  lh_check "LH_RESPONSE_PEERS" LH_RESPONSE_PEERS
    `!k:num->A->bool w old e m r cap ctx N J G d h.
    lh_site_responses k w old e m r cap ctx N J G d /\ (!i. lh_admissible N (d i) (h i))
    ==> lh_peer_installed k w e m r cap ctx N J G d h`;
  lh_check "LH_RESIDUAL_ACTIONS" LH_RESIDUAL_ACTIONS
    `!k:num->A->bool raw next limit xs ys w m r cap wide P c ns note.
    let l = APPEND xs ys and handler = lh_with_roots k next in
    let public = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let N = lh_role_mask k v public and J = lh_projection_tag public in
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_prefix_ready k raw handler limit l /\ lh_frozen_bank k v public P /\
    lh_fresh old (lh_names wide) /\ ~lh_named old c /\ lh_ctor_data k v public /\
    lh_ctor_data k y old /\ lh_prior_uses k y old /\ lh_agrees (lh_vocab old) y w /\ lh_live k e w
    ==> lh_projection_calls k w old e m r cap N J G /\
        (!ctx d. lh_fits k w r ctx d ==> lh_quot_observers k w e m r cap ctx N G d) /\
        (!ctx d. lh_fits k w r ctx d ==> lh_site_responses k w old e m r cap ctx N J G d) /\
        (!ctx d h. lh_binders ctx /\ lh_fits k w r ctx d /\ (!i. lh_admissible N (d i) (h i))
          ==> lh_watch k w e m r cap ctx N J G d h)`;;
