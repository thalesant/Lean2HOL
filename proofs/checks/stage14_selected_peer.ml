(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_COMMON_ANSWER; LH_PEER_END; LH_ANSWER_LAW;
     LH_CURRIED_PEER; LH_PEER_END_READ; LH_PEER_RESULT_READ;
     LH_WALK_LAST; LH_MAJOR_WALK; LH_PEER_BINDERS;
     LH_PEER_ARGUMENTS; LH_PEER_TERMINAL; LH_PEER_CURRY;
     LH_PEER_FULL; LH_SAME_CUT; LH_SHARED_VALUES;
     LH_SHARED_SOLUTION; LH_PACK_ANSWER; LH_SELECTED_PEER] in
  if List.length results <> 18 || List.length (List.sort_uniq compare results) <> 18
  then failwith "stage 14 selected_peer inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 selected_peer result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PEER_END_READ" LH_PEER_END_READ
    `!ans count vs i d xs ls ix x:A.
    let u = lh_row_values d (APPEND (APPEND xs ls) (APPEND ix [x])) in
    LENGTH xs = count /\ LENGTH ls = lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs)))
    ==> lh_peer_end ans count vs i u = ans xs ls ((i,ix),x)`;
  lh_check "LH_PEER_RESULT_READ" LH_PEER_RESULT_READ
    `!k:num->A->bool y r vs i d ls ix x.
    let u = lh_row_values d (APPEND ls (APPEND ix [x])) in
    i < LENGTH vs /\ LENGTH ls = lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs)))
    ==> lh_eval k y r u (lh_peer_result vs i) = lh_motive_code k ls (i,ix) x`;
  lh_check "LH_WALK_LAST" LH_WALK_LAST
    `!k:num->A->bool y r d es a zs u.
    lh_walk_fields k y r d (lh_ext es a) zs u <=>
      ?ix x. zs = APPEND ix [x] /\ u = lh_row_values d zs /\
        lh_walk_fields k y r d es ix (lh_row_values d ix) /\
        x IN lh_el k (lh_eval k y r (lh_row_values d ix) a)`;
  lh_check "LH_MAJOR_WALK" LH_MAJOR_WALK
    `!k:num->A->bool y r vs i d ls zs u.
    let a = EL i vs and p = lh_row_values d ls in
    lh_walk_fields k y r p (lh_major_tel a (LENGTH ls)) zs u <=>
    ?ix x. zs = APPEND ix [x] /\ u = lh_row_values p zs /\
       lh_walk_fields k y r d (lh_indices (lh_spec a)) ix (lh_row_values d ix) /\
       x IN lh_el k (lh_public_code k y r d vs (i,ix))`;
  lh_check "LH_PEER_BINDERS" LH_PEER_BINDERS
    `!es r cap p g ds. lh_align r cap p g es ds ==> lh_binders es`;
  lh_check "LH_PEER_ARGUMENTS" LH_PEER_ARGUMENTS
    `!k:num->A->bool y r ps vs v i args u.
    let d = \i. lh_star k in
    lh_walk_fields k y r d (lh_peer_tel ps vs v i) args u ==>
    ?xs ls ix x. args = APPEND (APPEND xs ls) (APPEND ix [x]) /\
      LENGTH xs = LENGTH ps /\ LENGTH ls = lh_width vs /\
      LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs))) /\
      lh_walk_fields k y r d (lh_shared ps vs v) (APPEND xs ls)
        (lh_row_values d (APPEND xs ls)) /\
      lh_walk_fields k y r (lh_row_values d xs) (lh_indices (lh_spec (EL i vs)))
        ix (lh_row_values (lh_row_values d xs) ix) /\
      x IN lh_el k (lh_public_code k y r (lh_row_values d xs) vs (i,ix))`;
  lh_check "LH_PEER_TERMINAL" LH_PEER_TERMINAL
    `!k:num->A->bool y r ps vs v i ans n u.
    let es = lh_peer_tel ps vs v i and z = lh_peer_result vs i in
    i < LENGTH vs /\ lh_binders es /\ lh_scoped n [] (lh_close es z) /\
    lh_answer_law k y r ps vs v i ans /\ lh_fits k y r es u
    ==> lh_eval k y r u z IN lh_class k (lh_leval r v) /\
        lh_peer_end ans (LENGTH ps) vs i u IN lh_el k (lh_eval k y r u z)`;
  lh_check "LH_PEER_CURRY" LH_PEER_CURRY
    `!k:num->A->bool y e n r cap ps vs v i pair ans.
    let start = \j. lh_star k in
    let es = lh_peer_tel ps vs v i and z = lh_peer_result vs i in
    let op = lh_curried_peer k y r ps vs v i ans in
    let ty = lh_eval k y r start (lh_peer_type ps vs v i) in
    oc_sizes k /\ lh_live k e y /\ i < LENGTH vs /\
    lh_stored_sig ps vs v r cap (lh_derives e n r cap) i pair /\
    lh_answer_law k y r ps vs v i ans
    ==> (?j. ty IN lh_class k j) /\ op IN lh_el k ty /\
        (!args u. lh_walk_fields k y r start es args u ==>
           lh_run_args k op args = lh_peer_end ans (LENGTH ps) vs i u)`;
  lh_check "LH_PEER_FULL" LH_PEER_FULL
    `!k:num->A->bool y e n r cap ps vs v i pair ans.
    let start = \j. lh_star k in
    let op = lh_curried_peer k y r ps vs v i ans in
    let ty = lh_eval k y r start (lh_peer_type ps vs v i) in
    oc_sizes k /\ lh_live k e y /\ i < LENGTH vs /\
    lh_stored_sig ps vs v r cap (lh_derives e n r cap) i pair /\
    lh_answer_law k y r ps vs v i ans
    ==> (?j. ty IN lh_class k j) /\ op IN lh_el k ty /\
        (!xs ls ix x.
          let d = lh_row_values start xs in
          LENGTH xs = LENGTH ps /\ LENGTH ls = lh_width vs /\
          lh_walk_fields k y r start (lh_shared ps vs v) (APPEND xs ls)
            (lh_row_values start (APPEND xs ls)) /\
          lh_walk_fields k y r d (lh_indices (lh_spec (EL i vs))) ix (lh_row_values d ix) /\
          x IN lh_el k (lh_public_code k y r d vs (i,ix))
          ==> lh_run_args k op (APPEND (APPEND xs ls) (APPEND ix [x])) =
              ans xs ls ((i,ix),x))`;
  lh_check "LH_SAME_CUT" LH_SAME_CUT
    `!xs ys ls ts:A list.
    APPEND xs ls = APPEND ys ts /\ LENGTH xs = LENGTH ys ==> xs = ys /\ ls = ts`;
  lh_check "LH_SHARED_VALUES" LH_SHARED_VALUES
    `!k:num->A->bool w y e m r rho cap fs h vs level xs ls.
    let ps = lh_pars (HD fs) and q = \j. lh_star k in
    let d = lh_row_values q xs in
    lh_prepared e /\ lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_check_families e m r cap fs ps h /\ LENGTH xs = LENGTH ps /\
    lh_walk_fields k y rho q (lh_shared ps vs level) (APPEND xs ls)
      (lh_row_values q (APPEND xs ls))
    ==> lh_walk_fields k w r q ps xs d /\ LENGTH ls = lh_width vs /\
    (!i. i < LENGTH vs ==>
       ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
           EL i ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_motive vs level i))) /\
    (!j. j < LENGTH (lh_rows vs) ==>
       ?p. LENGTH p = LENGTH vs + j /\
           (!h. h < LENGTH vs + j ==> EL h p = EL h ls) /\
           EL (LENGTH vs + j) ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_method vs j)))`;
  lh_check "LH_SHARED_SOLUTION" LH_SHARED_SOLUTION
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles y rho l limit level xs ls.
    let start = \i. lh_star k in
    let d = lh_row_values start xs in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    let j = lh_leval rho level in
    let goal = \w. lh_el k (lh_motive_code k ls (FST w) (SND w)) in
    let act = lh_run_method k ev d rows (\z. EL (LENGTH vs + z) ls) in
    lh_elim (APPEND e (lh_permit rho (lh_headers m wide))) m rho cap wide h level /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    (!xs d z. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k w r d wide z ==>
       lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z) /\
    LENGTH xs = LENGTH ps /\
    lh_walk_fields k y rho start (lh_shared ps vs level) (APPEND xs ls)
      (lh_row_values start (APPEND xs ls))
    ==> lh_walk_fields k w r start ps xs d /\ LENGTH ls = lh_width vs /\
        (!z. D z ==> lh_el k (public z) = lh_fiber sys z /\
              !x. x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k j) /\
        lh_methods sys goal act /\ lh_compatible sys goal act /\
        lh_solves sys goal act (lh_common_answer k w e m r cap wide ps h vs xs ls)`;
  lh_check "LH_PACK_ANSWER" LH_PACK_ANSWER
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles y rho l limit level i.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    lh_elim (APPEND e (lh_permit rho (lh_headers m wide))) m rho cap wide h level /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    (!xs d z. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k w r d wide z ==>
       lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z) /\
    i < LENGTH vs
    ==> lh_answer_law k y rho ps vs level i
          (lh_common_answer k w e m r cap wide ps h vs)`;
  lh_check "LH_SELECTED_PEER" LH_SELECTED_PEER
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows q roots bundles i history limit.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    let ans = lh_common_answer k w e m b cap wide ps h vs and start = \j. lh_star k in
    let op = lh_curried_peer k y r ps vs l i ans in
    let ty = lh_eval k y r start (lh_peer_type ps vs l i) in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    MEM (lh_peers n l peers tys rows) packs /\
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f) /\
    i < LENGTH vs /\ lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w b (\j. lh_star k) ps xs d /\ lh_index_domain k w b d wide z ==>
       lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z)
    ==> lh_answer_law k y r ps vs l i ans /\
        lh_stored_sig ps vs l r cap (lh_derives out n r cap) i (EL i tys) /\
        (?j. ty IN lh_class k j) /\ op IN lh_el k ty /\
        (!xs ls ix x.
          let d = lh_row_values start xs in
          LENGTH xs = LENGTH ps /\ LENGTH ls = lh_width vs /\
          lh_walk_fields k y r start (lh_shared ps vs l) (APPEND xs ls)
            (lh_row_values start (APPEND xs ls)) /\
          lh_walk_fields k y r d (lh_indices (lh_spec (EL i vs))) ix (lh_row_values d ix) /\
          x IN lh_el k (lh_public_code k y r d vs (i,ix))
          ==> lh_run_args k op (APPEND (APPEND xs ls) (APPEND ix [x])) =
              ans xs ls ((i,ix),x))`;;
