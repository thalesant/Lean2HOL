(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_TAG_AT; LH_PERMITTED_TAG; LH_TAG_ROW;
     LH_ORDINARY_ENTRY; LH_NOTES_LOCAL; LH_NOTES_GROUND;
     LH_SCOPE_NOTES_AT; LH_NOTES_AGREE; LH_NOTES_SUPPORT_AT;
     LH_ROW_INPUT_SCOPE; LH_ROW_DEFAULTS; LH_SLOT_PROGRAM;
     LH_TAGS_FRESH; LH_PROGRAM_TAGS; LH_COMPONENT_TAGS;
     LH_PUBLIC_TAG_AT; LH_TAG_UNIQUE; LH_HISTORY_TAG_ROW;
     LH_ROW_ASSIGNMENT; LH_HISTORY_ROW_STACK; LH_ORDINARY_ENTRY_FLOW;
     LH_ORDINARY_ENTRY_CLEAN] in
  if List.length results <> 22 || List.length (List.sort_uniq compare results) <> 22
  then failwith "stage 14 row_stack inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 row_stack result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_NOTES_LOCAL" LH_NOTES_LOCAL
    `!k:num->A->bool w r N J G d p u q l t.
    lh_scope l t /\ (!i. i < l ==> d i = u i /\ p i = q i) ==>
    lh_notes k w r N J G d p t = lh_notes k w r N J G u q t`;
  lh_check "LH_NOTES_GROUND" LH_NOTES_GROUND
    `!t k:num->A->bool w s r N J G d p.
    lh_notes k w s N J G d p (lh_ground r t) = lh_notes k w r N J G d p t`;
  lh_check "LH_SCOPE_NOTES_AT" LH_SCOPE_NOTES_AT
    `!k:num->A->bool w r b N J G d p u q n l t.
    lh_scope l t /\ lh_uscope n t /\ list_of_seq r n = list_of_seq b n /\
    (!i. i < l ==> d i = u i /\ p i = q i) ==>
    lh_notes k w r N J G d p t = lh_notes k w b N J G u q t`;
  lh_check "LH_NOTES_AGREE" LH_NOTES_AGREE
    `!S k:num->A->bool w v r N J K G H.
    lh_agrees S w v /\ (!z. z IN S ==> G z = H z) /\
    (!f i. lh_projection f i IN S ==> J f = K f) ==>
    !t. lh_reads S r t ==>
      !d p. lh_notes k w r N J G d p t = lh_notes k v r N K H d p t`;
  lh_check "LH_NOTES_SUPPORT_AT" LH_NOTES_SUPPORT_AT
    `!S k:num->A->bool w v r b N J K G H d p u q n l t.
    lh_scope l t /\ lh_uscope n t /\ list_of_seq r n = list_of_seq b n /\
    (!i. i < l ==> d i = u i /\ p i = q i) /\
    lh_reads S r t /\ lh_agrees S w v /\ (!z. z IN S ==> G z = H z) /\
    (!f i. lh_projection f i IN S ==> J f = K f) ==>
    lh_eval k w r d t = lh_eval k v b u t /\
    lh_notes k w r N J G d p t = lh_notes k v b N K H u q t`;
  lh_check "LH_ROW_INPUT_SCOPE" LH_ROW_INPUT_SCOPE
    `!e n r cap ps vs v peers z row.
    lh_row_check e n r cap ps vs v peers z row ==>
    let t = lh_row_body (lh_formals n) vs peers z in
    lh_scope ((LENGTH ps + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs z))) t /\
    lh_uscope n t`;
  lh_check "LH_ROW_DEFAULTS" LH_ROW_DEFAULTS
    `!k:num->A->bool w r N J G d h u q args obs t xs s.
    LENGTH args = LENGTH obs /\ lh_scope (LENGTH args + LENGTH xs) t ==>
    lh_row_notes k w r N J G (lh_row_values (lh_row_values d args))
      (lh_row_values h obs) t xs s =
    lh_row_notes k w r N J G (lh_row_values (lh_row_values u args))
      (lh_row_values q obs) t xs s`;
  lh_check "LH_SLOT_PROGRAM" LH_SLOT_PROGRAM
    `!k:num->A->bool w r N J G d h u args s n vs peers i xs ev.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    let t = lh_row_body (lh_formals n) vs peers i in
    lh_scope (LENGTH args + LENGTH xs) t ==>
    lh_row_notes k w r N J G (lh_row_values (lh_row_values u (MAP E args)))
      (lh_row_values (\i. {}) (MAP R args)) (lh_inst s t) xs ev =
    lh_peer_program k w r N J G d h args s n vs peers i xs ev`;
  lh_check "LH_TAGS_FRESH" LH_TAGS_FRESH
    `!fs f e. lh_fresh e (lh_names fs) /\ MEM f fs ==>
    PAIRWISE (\x y. ~(x = y)) (MAP lh_cname (lh_ctors f))`;
  lh_check "LH_PROGRAM_TAGS" LH_PROGRAM_TAGS
    `!l cap f. lh_program lh_catalog cap [] l /\ lh_listed (lh_record_run [] l) f ==>
    PAIRWISE (\x y. ~(x = y)) (MAP lh_cname (lh_ctors f))`;
  lh_check "LH_COMPONENT_TAGS" LH_COMPONENT_TAGS
    `!l cap n v vs peers rows i.
    lh_program lh_catalog cap [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ i < LENGTH vs ==>
    PAIRWISE (\x y. ~(x = y)) (MAP lh_cname (lh_ctors (lh_spec (EL i vs))))`;
  lh_check "LH_PUBLIC_TAG_AT" LH_PUBLIC_TAG_AT
    `!vs i z j. lh_row_at vs i z j ==>
    j < LENGTH (MAP lh_cname (lh_ctors (lh_spec (EL i vs)))) /\
    EL j (MAP lh_cname (lh_ctors (lh_spec (EL i vs)))) = lh_cname (lh_row_ctor vs z)`;
  lh_check "LH_TAG_UNIQUE" LH_TAG_UNIQUE
    `!vs i c z u.
    PAIRWISE (\x y. ~(x = y)) (MAP lh_cname (lh_ctors (lh_spec (EL i vs)))) /\
    lh_tag_at vs i c z /\ lh_tag_at vs i c u ==> z = u`;
  lh_check "LH_HISTORY_TAG_ROW" LH_HISTORY_TAG_ROW
    `!l cap n v vs peers rows i z j.
    lh_program lh_catalog cap [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ lh_row_at vs i z j
    ==> let c = lh_cname (lh_row_ctor vs z) in
        lh_permitted_tag vs i c /\
        lh_tag_row n vs peers i c = lh_row_body (lh_formals n) vs peers z`;
  lh_check "LH_ROW_ASSIGNMENT" LH_ROW_ASSIGNMENT
    `!k:num->A->bool w r N J G d p us t xs s.
    lh_row_notes k w (lh_from_list (MAP (lh_leval r) us)) N J G d p t xs s =
    lh_row_notes k w r N J G d p (lh_inst (lh_actuals us) t) xs s`;
  lh_check "LH_HISTORY_ROW_STACK" LH_HISTORY_ROW_STACK
    `!k:num->A->bool w r N J G d l cap n v vs peers rows i z j us args obs ix ev a xs s.
    let c = lh_cname (lh_row_ctor vs z) in
    let major = lh_build_notes c xs s in
    lh_program lh_catalog cap [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ lh_row_at vs i z j /\
    LENGTH args = lh_pcount vs + lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs))) /\
    ALL2 (lh_admissible N) args obs /\ ALL2 (lh_admissible N) ix ev /\
    lh_admissible N a major ==>
    lh_asks (APPEND args (APPEND ix [a])) (APPEND obs (APPEND ev [major]))
      (lh_ordinary_entry k w N J G d n vs peers i (MAP (lh_leval r) us)) =
    lh_row_notes k w r N J G (lh_row_values (lh_row_values d args))
      (lh_row_values (\i. {}) obs)
      (lh_inst (lh_actuals us) (lh_row_body (lh_formals n) vs peers z)) xs s`;
  lh_check "LH_ORDINARY_ENTRY_FLOW" LH_ORDINARY_ENTRY_FLOW
    `!k:num->A->bool w N J G:(X->bool)->lh_symbol->A lh_note->bool d n vs peers i ns.
    (!z. lh_flow (\s. G s z)) ==>
    lh_flow (\s. lh_ordinary_entry k w N J (G s) d n vs peers i ns)`;
  lh_check "LH_ORDINARY_ENTRY_CLEAN" LH_ORDINARY_ENTRY_CLEAN
    `!k:num->A->bool w N J G d n vs peers i ns.
    (!z. lh_pure (G z)) ==> lh_pure (lh_ordinary_entry k w N J G d n vs peers i ns)`;;
