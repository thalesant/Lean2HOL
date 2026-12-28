(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_STABLE_ROLES; LH_PUBLIC_INSTRUCTIONS; LH_FROZEN_BANK;
     LH_ROLE_ONCE; LH_RETAIN_ROLE; LH_HISTORY_ROLES;
     LH_PREFIX_ROLES; LH_STABLE_VALUE; LH_SCOPE_NUM_MASK;
     LH_STABLE_TEXT; LH_SCOPE_BYTES; LH_RESTRICT_DELTA;
     LH_SCOPE_DELTA; LH_FREEZE_BANK; LH_FROZEN_GROUP;
     LH_PREFIX_INCLUDES; LH_FROZEN_SCOPE; LH_FROZEN_INSTRUCTIONS] in
  if List.length results <> 18 || List.length (List.sort_uniq compare results) <> 18
  then failwith "stage 14 frozen_instructions inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 frozen_instructions result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ROLE_ONCE" LH_ROLE_ONCE
    `!tx e r cap items op c i.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof op c) items ==> ~MEM (lh_roleof op i) e`;
  lh_check "LH_RETAIN_ROLE" LH_RETAIN_ROLE
    `!l cap e op i. lh_program lh_catalog cap e l /\ MEM (lh_roleof op i) e
    ==> !c. MEM (lh_roleof op c) (lh_record_run e l) <=> MEM (lh_roleof op c) e`;
  lh_check "LH_HISTORY_ROLES" LH_HISTORY_ROLES
    `!l cap e. lh_program lh_catalog cap e l ==> lh_stable_roles e (lh_record_run e l)`;
  lh_check "LH_PREFIX_ROLES" LH_PREFIX_ROLES
    `!xs ys cap. lh_program lh_catalog cap [] (APPEND xs ys) ==>
      lh_stable_roles (lh_record_run [] xs) (lh_record_run [] (APPEND xs ys))`;
  lh_check "LH_STABLE_VALUE" LH_STABLE_VALUE
    `!old e w:lh_symbol->A list->A v ks op.
    lh_stable_roles old e /\ lh_agrees (lh_vocab old) v w /\ lh_present old ks /\ MEM op ks
    ==> lh_val v e op = lh_val w old op`;
  lh_check "LH_SCOPE_NUM_MASK" LH_SCOPE_NUM_MASK
    `!old e exp w:lh_symbol->A list->A v k.
    lh_stable_roles old e /\ lh_agrees (lh_vocab old) v w /\ lh_static old exp
    ==> lh_present exp lh_nat_roles ==> lh_num_mask k w exp (lh_role_mask k v e)`;
  lh_check "LH_STABLE_TEXT" LH_STABLE_TEXT
    `!old e exp ns.
    lh_stable_roles old e /\ lh_static old exp /\ lh_present exp lh_text_roles
    ==> lh_present old lh_text_roles /\ lh_present e lh_text_roles /\
        lh_apply (lh_sym e lh_r_oflist) (lh_chars e ns) =
        lh_apply (lh_sym old lh_r_oflist) (lh_chars old ns) /\
        lh_apply (lh_sym exp lh_r_oflist) (lh_chars exp ns) =
        lh_apply (lh_sym old lh_r_oflist) (lh_chars old ns)`;
  lh_check "LH_SCOPE_BYTES" LH_SCOPE_BYTES
    `!k:num->A->bool xs limit e exp v w r N J P G d h.
    let old = lh_record_run [] xs in
    lh_program lh_catalog limit [] xs /\ lh_stable_roles old e /\ lh_static old exp /\
    lh_agrees (lh_vocab old) v w /\ (!z. z IN lh_vocab old ==> G z = P z) /\
    (lh_present e lh_text_roles ==> lh_string_notes k v e r N J P d h)
    ==> lh_present exp lh_text_roles ==> lh_string_notes k w exp r N J G d h`;
  lh_check "LH_RESTRICT_DELTA" LH_RESTRICT_DELTA
    `!k:num->A->bool v public N J u tag D P xs limit m r cap d h c us a j b.
    let old = lh_record_run [] xs in
    lh_program lh_catalog limit [] xs /\ lh_includes old public /\
    lh_issued_notes k v public N J u tag D P /\
    lh_decl old m r cap c us a /\ MEM (lh_delta c j b) old
    ==> P (lh_global c (MAP (lh_leval r) us)) =
         lh_notes k v r N J P d h (lh_inst (lh_actuals us) b) /\
        lh_reads (lh_vocab old) r (lh_inst (lh_actuals us) b)`;
  lh_check "LH_SCOPE_DELTA" LH_SCOPE_DELTA
    `!k:num->A->bool v public N J u tag D P xs limit m r cap d h w G exp.
    let old = lh_record_run [] xs in
    lh_program lh_catalog limit [] xs /\ lh_includes old public /\
    lh_issued_notes k v public N J u tag D P /\ lh_prepared old /\
    lh_same_keys old exp /\ lh_active_names old exp /\ lh_static old exp /\
    lh_agrees (lh_vocab old) v w /\ (!z. z IN lh_vocab old ==> G z = P z)
    ==> !c j us b a. lh_decl exp m r cap c us a /\ MEM (lh_delta c j b) exp
        ==> G (lh_global c (MAP (lh_leval r) us)) =
            lh_notes k w r N J G d h (lh_inst (lh_actuals us) b)`;
  lh_check "LH_FREEZE_BANK" LH_FREEZE_BANK
    `!k:num->A->bool v l limit. lh_program lh_catalog limit [] l
    ==> ?P. lh_frozen_bank k v (lh_record_run [] l) P`;
  lh_check "LH_FROZEN_GROUP" LH_FROZEN_GROUP
    `!k:num->A->bool v public P old e wide c ns note.
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_frozen_bank k v public P /\ lh_prepared old /\ lh_indexed old /\
    lh_fresh old (lh_names wide) /\ ~lh_named old c /\ lh_static old e /\ lh_includes old public
    ==> !n l vs peers rows i ls. MEM (lh_group n l vs peers rows) e /\ i < LENGTH peers
        ==> G (lh_global (EL i peers) ls) = lh_public_instructions k v public n l vs peers i ls P`;
  lh_check "LH_PREFIX_INCLUDES" LH_PREFIX_INCLUDES
    `!xs ys. lh_includes (lh_record_run [] xs) (lh_record_run [] (APPEND xs ys))`;
  lh_check "LH_FROZEN_SCOPE" LH_FROZEN_SCOPE
    `!k:num->A->bool raw next limit xs ys w m r cap wide P c ns note.
    let l = APPEND xs ys and handler = lh_with_roots k next in
    let public = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let N = lh_role_mask k v public and J = lh_projection_tag public in
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_prefix_ready k raw handler limit l /\ lh_frozen_bank k v public P /\
    lh_fresh old (lh_names wide) /\ ~lh_named old c /\
    lh_ctor_data k y old /\ lh_prior_uses k y old /\ lh_agrees (lh_vocab old) y w /\ lh_live k e w
    ==> lh_agrees (lh_vocab old) v w /\ (!z. z IN lh_vocab old ==> G z = P z) /\
        (!n h vs peers rows i ls. MEM (lh_group n h vs peers rows) e /\ i < LENGTH peers
           ==> G (lh_global (EL i peers) ls) = lh_public_instructions k v public n h vs peers i ls P) /\
        lh_projection_calls k w old e m r cap N J G /\
        (!ctx d. lh_fits k w r ctx d ==> lh_quot_observers k w e m r cap ctx N G d) /\
        (!ctx d h. lh_binders ctx /\ lh_fits k w r ctx d /\ (!i. lh_admissible N (d i) (h i)) /\
            lh_peer_installed k w e m r cap ctx N J G d h
          ==> lh_watch k w e m r cap ctx N J G d h)`;
  lh_check "LH_FROZEN_INSTRUCTIONS" LH_FROZEN_INSTRUCTIONS
    `!k:num->A->bool raw next limit l.
    let handler = lh_with_roots k next in
    let public = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    let N = lh_role_mask k v public and J = lh_projection_tag public in
    lh_prefix_ready k raw handler limit l
    ==> ?P. lh_frozen_bank k v public P /\
        !xs ys w m r cap wide c ns note.
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let G = lh_overlay P wide (lh_global c ns) note in
    l = APPEND xs ys /\
    lh_fresh old (lh_names wide) /\ ~lh_named old c /\
    lh_ctor_data k y old /\ lh_prior_uses k y old /\ lh_agrees (lh_vocab old) y w /\ lh_live k e w
    ==> lh_agrees (lh_vocab old) v w /\ (!z. z IN lh_vocab old ==> G z = P z) /\
        (!n h vs peers rows i ls. MEM (lh_group n h vs peers rows) e /\ i < LENGTH peers
           ==> G (lh_global (EL i peers) ls) = lh_public_instructions k v public n h vs peers i ls P) /\
        lh_projection_calls k w old e m r cap N J G /\
        (!ctx d. lh_fits k w r ctx d ==> lh_quot_observers k w e m r cap ctx N G d) /\
        (!ctx d h. lh_binders ctx /\ lh_fits k w r ctx d /\ (!i. lh_admissible N (d i) (h i)) /\
            lh_peer_installed k w e m r cap ctx N J G d h
          ==> lh_watch k w e m r cap ctx N J G d h)`;;
