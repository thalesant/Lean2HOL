(* Audit all results and compare every lemma with its expected conclusion. *)
let () =
  let results =
    [LH_BLOCK_REGISTER; LH_BLOCK_TX; LH_RECORD_ITEMS;
     LH_RECORD_BLOCK; LH_LOCATE_BLOCK; LH_REQUEST_PREFIX;
     LH_NO_CTOR_ALIAS; LH_BLOCK_SIGNATURE; LH_ISSUED_HEADER;
     LH_HEADER_PERSISTENCE; LH_HEADER_LOOKUP; LH_RECORD_NONEMPTY;
     LH_RECORD_REQUESTS; LH_SELECTED_RECORD; LH_OWNER_ORIGIN;
     LH_WALK_FUNCTIONAL; LH_CHECKED_WALK; LH_OWNER_WALKS;
     LH_OWNER_AT; LH_REALIZE_OWNER; LH_RUN_RESTRICT;
     LH_SPECIALIZED_OWNER; LH_INSTALLED_OWNER] in
  if List.length results <> 23 || List.length (List.sort_uniq compare results) <> 23
  then failwith "Stage 14 owner inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 owner result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_BLOCK_REGISTER" LH_BLOCK_REGISTER
    `!m gs vs packs n fs nr.
    MEM (lh_block n fs nr) (lh_block_items m gs vs packs)
    ==> n = m /\ fs = gs`;
  lh_check "LH_BLOCK_TX" LH_BLOCK_TX
    `!tx catalog e r cap items n fs nr.
    lh_transaction catalog e r cap tx (APPEND e items) /\
    MEM (lh_block n fs nr) items
    ==> ?ks hits wide vs packs. tx = lh_inductives n fs ks hits wide vs packs`;
  lh_check "LH_RECORD_ITEMS" LH_RECORD_ITEMS
    `!cap e a t.
    lh_step_check lh_catalog cap e a /\ MEM t (lh_contribution a) /\
    (!c ns. ~(t = lh_checked c ns))
    ==> MEM t (FST (SND a))`;
  lh_check "LH_RECORD_BLOCK" LH_RECORD_BLOCK
    `!cap e a n fs nr.
    lh_step_check lh_catalog cap e a /\ MEM (lh_block n fs nr) (lh_contribution a)
    ==> ?ks hits wide vs packs. FST a = lh_inductives n fs ks hits wide vs packs`;
  lh_check "LH_LOCATE_BLOCK" LH_LOCATE_BLOCK
    `!l e n fs nr.
    MEM (lh_block n fs nr) (lh_record_run e l)
    ==> MEM (lh_block n fs nr) e \/
        ?xs a ys. l = APPEND xs (CONS a ys) /\ MEM (lh_block n fs nr) (lh_contribution a)`;
  lh_check "LH_REQUEST_PREFIX" LH_REQUEST_PREFIX
    `!xs a ys cap.
    lh_program lh_catalog cap [] (APPEND xs (CONS a ys))
    ==> let old = lh_record_run [] xs in
        lh_prepared old /\ lh_indexed old /\ lh_step_check lh_catalog cap old a /\
        lh_same_keys (lh_record_out old a) (lh_record_run [] (APPEND xs (CONS a ys)))`;
  lh_check "LH_NO_CTOR_ALIAS" LH_NO_CTOR_ALIAS
    `!e fs f g c.
    lh_fresh e (lh_names fs) /\ MEM f fs /\ MEM g fs /\ MEM c (lh_ctors g)
    ==> ~(lh_name f = lh_cname c)`;
  lh_check "LH_BLOCK_SIGNATURE" LH_BLOCK_SIGNATURE
    `!e m fs vs packs f j t.
    lh_fresh e (lh_names fs) /\
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
    MEM f fs
    ==> (MEM (lh_sig (lh_name f) j t) (lh_block_items m fs vs packs) <=>
         j = m /\ t = lh_header f)`;
  lh_check "LH_ISSUED_HEADER" LH_ISSUED_HEADER
    `!cap e a m fs ks hits wide vs packs f.
    lh_step_check lh_catalog cap e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ MEM f fs
    ==> lh_fresh e [lh_name f] /\
        (!j t. MEM (lh_sig (lh_name f) j t) (lh_contribution a) <=>
               j = m /\ t = lh_header f)`;
  lh_check "LH_HEADER_PERSISTENCE" LH_HEADER_PERSISTENCE
    `!e fs m r. lh_fresh e (lh_names fs)
    ==> lh_same_keys e (APPEND e (lh_permit r (lh_headers m fs)))`;
  lh_check "LH_HEADER_LOOKUP" LH_HEADER_LOOKUP
    `!e a sigs f n m r cap us.
    lh_prepared e /\ lh_same_keys (lh_record_out e a) sigs /\ ~MEM lh_templates sigs /\
    lh_fresh e [lh_name f] /\
    (!j t. MEM (lh_sig (lh_name f) j t) (lh_contribution a) <=> j = n /\ t = lh_header f) /\
    (?x. lh_decl sigs m r cap (lh_name f) us x)
    ==> MEM (lh_checked (lh_name f) (MAP (lh_leval r) us)) (lh_contribution a) /\
        (!x. lh_decl sigs m r cap (lh_name f) us x ==> x = lh_inst (lh_actuals us) (lh_header f))`;
  lh_check "LH_RECORD_NONEMPTY" LH_RECORD_NONEMPTY
    `!cap e a m fs ks hits wide vs packs.
    lh_step_check lh_catalog cap e a /\
    FST a = lh_inductives m fs ks hits wide vs packs
    ==> ?f. MEM f fs`;
  lh_check "LH_RECORD_REQUESTS" LH_RECORD_REQUESTS
    `!cap e a n fs ks hits wide vs packs sigs m r bound ps us qs.
    lh_prepared e /\ lh_step_check lh_catalog cap e a /\
    FST a = lh_inductives n fs ks hits wide vs packs /\
    lh_same_keys (lh_record_out e a) sigs /\ ~MEM lh_templates sigs /\
    (!f. MEM f fs ==> lh_k52 sigs m r bound ps us qs f)
    ==> !f. MEM f fs ==>
        MEM (lh_checked (lh_name f) (MAP (lh_leval r) us)) (lh_contribution a) /\
        (!x. lh_decl sigs m r bound (lh_name f) us x ==> x = lh_inst (lh_actuals us) (lh_header f))`;
  lh_check "LH_SELECTED_RECORD" LH_SELECTED_RECORD
    `!e a cap n fs nr sigs m r bound ps us qs.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog cap e a /\
    MEM (lh_block n fs nr) (lh_contribution a) /\ LENGTH us = n /\
    lh_same_keys (lh_record_out e a) sigs /\ ~MEM lh_templates sigs /\
    (!f. MEM f fs ==> lh_k52 sigs m r bound ps us qs f)
    ==> let b = lh_select_levels e a (MAP (lh_leval r) us) in
        list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
        (?ks hits wide vs packs.
          FST a = lh_inductives (LENGTH us) fs ks hits wide vs packs /\
          lh_install e (LENGTH us) b (lh_select_cap e a) fs ks hits wide vs packs
              (APPEND e (FST (SND a)))) /\
        (!f x. MEM f fs /\ lh_decl sigs m r bound (lh_name f) us x ==>
                 x = lh_inst (lh_actuals us) (lh_header f))`;
  lh_check "LH_OWNER_ORIGIN" LH_OWNER_ORIGIN
    `!l cap sigs m r bound ps h fs us qs.
    lh_program lh_catalog cap [] l /\
    lh_same_keys (lh_record_run [] l) sigs /\ ~MEM lh_templates sigs /\
    lh_copy_guards (lh_record_run [] l) sigs m r bound ps h (lh_nested fs us qs)
    ==> ?xs a ys. l = APPEND xs (CONS a ys) /\
        let e = lh_record_run [] xs in
        let b = lh_select_levels e a (MAP (lh_leval r) us) in
        list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
        (?ks hits wide vs packs.
          FST a = lh_inductives (LENGTH us) fs ks hits wide vs packs /\
          lh_install e (LENGTH us) b (lh_select_cap e a) fs ks hits wide vs packs
              (APPEND e (FST (SND a)))) /\
        (!f x. MEM f fs /\ lh_decl sigs m r bound (lh_name f) us x ==>
                 x = lh_inst (lh_actuals us) (lh_header f))`;
  lh_check "LH_WALK_FUNCTIONAL" LH_WALK_FUNCTIONAL
    `!ps k:num->A->bool v r d xs u y.
    lh_walk_fields k v r d ps xs u /\ lh_walk_fields k v r d ps xs y ==> u = y`;
  lh_check "LH_CHECKED_WALK" LH_CHECKED_WALK
    `!k:num->A->bool v e m b cap fs ps h xs u.
    oc_sizes k /\ lh_live k e v /\ lh_check_families e m b cap fs ps h /\
    lh_walk_fields k v b (\j. lh_star k) ps xs u
    ==> !f. MEM f fs ==> lh_walk_fields k v b (\j. lh_star k) (lh_pars f) xs u`;
  lh_check "LH_OWNER_WALKS" LH_OWNER_WALKS
    `!k:num->A->bool w v e old m r cap g us qs d b bound fs ps h.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!f. MEM f fs ==> lh_k52 e m r cap g us qs f) /\
    (!f x. MEM f fs /\ lh_decl e m r cap (lh_name f) us x ==>
           x = lh_inst (lh_actuals us) (lh_header f)) /\
    lh_live k old v /\ lh_agrees (lh_vocab old) v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    lh_check_families old (LENGTH us) b bound fs ps h
    ==> ?u. lh_walk_fields k v b (\j. lh_star k) ps (MAP (lh_eval k w r d) qs) u /\
          (!i. i < LENGTH qs ==> lh_eval k w r d (lh_feed lh_var qs i) = u i) /\
          (!f js. MEM f fs ==>
             (lh_index_spine k (lh_eval k w r) d (lh_indices (lh_special g us qs f)) js <=>
              lh_index_spine k (lh_eval k v b) u (lh_indices f) js))`;
  lh_check "LH_REALIZE_OWNER" LH_REALIZE_OWNER
    `!k:num->A->bool w v e old m r cap g us qs d fs a.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!f. MEM f fs ==> lh_k52 e m r cap g us qs f) /\
    (!f x. MEM f fs /\ lh_decl e m r cap (lh_name f) us x ==>
           x = lh_inst (lh_actuals us) (lh_header f)) /\
    lh_live k old v /\ lh_agrees (lh_vocab old) v w /\
    (let b = lh_select_levels old a (MAP (lh_leval r) us) in
     list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
     ?ks hits wide vs packs.
       FST a = lh_inductives (LENGTH us) fs ks hits wide vs packs /\
       lh_install old (LENGTH us) b (lh_select_cap old a) fs ks hits wide vs packs
              (APPEND old (FST (SND a))))
    ==> lh_owner_at k w r g d fs us qs old v a`;
  lh_check "LH_RUN_RESTRICT" LH_RUN_RESTRICT
    `!l e w:lh_symbol->A list->A v.
    lh_agrees (lh_vocab (lh_record_run e l)) w v ==> lh_agrees (lh_vocab e) w v`;
  lh_check "LH_SPECIALIZED_OWNER" LH_SPECIALIZED_OWNER
    `!k:num->A->bool raw handler l cap w sigs m r bound ps h fs us qs d.
    let e = lh_record_run [] l and y = lh_build k raw handler [] (lh_initial k) l in
    oc_sizes k /\ lh_program lh_catalog cap [] l /\
    lh_ax k raw handler [] (lh_initial k) l /\ lh_remaining k raw handler [] (lh_initial k) l /\
    lh_same_keys e sigs /\ lh_live k sigs w /\ lh_agrees (lh_vocab e) y w /\
    lh_fits k w r ps d /\ lh_copy_guards e sigs m r bound ps h (lh_nested fs us qs)
    ==> ?xs a ys. l = APPEND xs (CONS a ys) /\
          lh_owner_at k w r ps d fs us qs (lh_record_run [] xs)
            (lh_build k raw handler [] (lh_initial k) xs) a`;
  lh_check "LH_INSTALLED_OWNER" LH_INSTALLED_OWNER
    `!k:num->A->bool raw handler l cap m r bound gs keys hits wide vs packs out fs us qs zs d.
    let e = lh_record_run [] l and y = lh_build k raw handler [] (lh_initial k) l in
    let ps = lh_pars (HD gs) and h = lh_height (HD gs) in
    let w = lh_root_table k y e m r bound gs wide ps h vs in
    oc_sizes k /\ lh_program lh_catalog cap [] l /\
    lh_ax k raw handler [] (lh_initial k) l /\ lh_remaining k raw handler [] (lh_initial k) l /\
    lh_install e m r bound gs keys hits wide vs packs out /\
    MEM (lh_nested fs us qs) keys /\ lh_walk_fields k y r (\j. lh_star k) ps zs d
    ==> ?xs a ys. l = APPEND xs (CONS a ys) /\
          lh_owner_at k w r ps d fs us qs (lh_record_run [] xs)
            (lh_build k raw handler [] (lh_initial k) xs) a`;;
