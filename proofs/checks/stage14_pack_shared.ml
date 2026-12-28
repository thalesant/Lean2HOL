(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_ALIGN_CUT; LH_WALK_CUT; LH_WALK_POSITION;
     LH_SHARED_ENTRIES; LH_SHARED_ARGUMENTS; LH_STORED_CUT;
     LH_FITS_CANONICAL; LH_STORED_SHARED; LH_PACK_TELESCOPE;
     LH_PACK_PARAMETERS; LH_PACK_SHARED] in
  if List.length results <> 11 || List.length (List.sort_uniq compare results) <> 11
  then failwith "stage 14 pack_shared inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 pack_shared result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ALIGN_CUT" LH_ALIGN_CUT
    `!es r cap p g ts ds.
    lh_align r cap p g (APPEND es ts) ds ==>
    ?xs ys. ds = APPEND xs ys /\ lh_align r cap p g es xs /\
            lh_align r cap p (APPEND g es) ts ys`;
  lh_check "LH_WALK_CUT" LH_WALK_CUT
    `!es k:num->A->bool w r d ts xs u.
    lh_walk_fields k w r d (APPEND es ts) xs u
    ==> ?ys zs p. xs = APPEND ys zs /\ lh_walk_fields k w r d es ys p /\
                    lh_walk_fields k w r p ts zs u`;
  lh_check "LH_WALK_POSITION" LH_WALK_POSITION
    `!es k:num->A->bool w r d xs u i a.
    lh_walk_fields k w r d es xs u /\ i < LENGTH es /\ EL i es = lh_assume a
    ==> ?ls. LENGTH ls = i /\ (!j. j < i ==> EL j ls = EL j xs) /\
             EL i xs IN lh_el k (lh_eval k w r (lh_row_values d ls) a)`;
  lh_check "LH_SHARED_ENTRIES" LH_SHARED_ENTRIES
    `!k:num->A->bool y r d vs v ls u.
    let es = APPEND (MAP (lh_assume o lh_motive vs v) (lh_enum vs))
                    (MAP (lh_assume o lh_method vs) (lh_enum (lh_rows vs))) in
    lh_walk_fields k y r d es ls u ==>
    LENGTH ls = lh_width vs /\ u = lh_row_values d ls /\
    (!i. i < LENGTH vs ==>
       ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
           EL i ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_motive vs v i))) /\
    (!j. j < LENGTH (lh_rows vs) ==>
       ?p. LENGTH p = LENGTH vs + j /\
           (!h. h < LENGTH vs + j ==> EL h p = EL h ls) /\
           EL (LENGTH vs + j) ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_method vs j)))`;
  lh_check "LH_SHARED_ARGUMENTS" LH_SHARED_ARGUMENTS
    `!k:num->A->bool y r q ps vs v args u.
    lh_walk_fields k y r q (lh_shared ps vs v) args u ==>
    ?xs ls d. args = APPEND xs ls /\ LENGTH xs = LENGTH ps /\
      lh_walk_fields k y r q ps xs d /\ d = lh_row_values q xs /\
      u = lh_row_values d ls /\ LENGTH ls = lh_width vs /\
    (!i. i < LENGTH vs ==>
       ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
           EL i ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_motive vs v i))) /\
    (!j. j < LENGTH (lh_rows vs) ==>
       ?p. LENGTH p = LENGTH vs + j /\
           (!h. h < LENGTH vs + j ==> EL h p = EL h ls) /\
           EL (LENGTH vs + j) ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_method vs j)))`;
  lh_check "LH_STORED_CUT" LH_STORED_CUT
    `!k:num->A->bool y e n r cap ps vs v i pair.
    let p = lh_derives e n r cap and sh = lh_shared ps vs v in
    let maj = lh_major_tel (EL i vs) (lh_width vs) in
    oc_sizes k /\ lh_live k e y /\ lh_stored_sig ps vs v r cap p i pair
    ==> ?ds ts. FST pair = APPEND ds ts /\
      p (lh_ctx sh) /\ p (lh_ctx ds) /\
      lh_align r cap p [] sh ds /\ lh_align r cap p sh maj ts /\
      lh_binders ds /\ LENGTH ds = LENGTH sh /\
      (!d xs u. lh_walk_fields k y r d ds xs u <=> lh_walk_fields k y r d sh xs u) /\
      (!d xs u. lh_fits k y r sh d ==>
         (lh_walk_fields k y r d ts xs u <=> lh_walk_fields k y r d maj xs u))`;
  lh_check "LH_FITS_CANONICAL" LH_FITS_CANONICAL
    `!ds k:num->A->bool y r n t u d.
    lh_binders ds /\ lh_scoped n [] (lh_close ds t) /\ lh_fits k y r ds u
    ==> let xs = REVERSE (list_of_seq u (LENGTH ds)) in
        lh_walk_fields k y r d ds xs (lh_row_values d xs) /\
        (!i. i < LENGTH ds ==> lh_row_values d xs i = u i)`;
  lh_check "LH_STORED_SHARED" LH_STORED_SHARED
    `!k:num->A->bool y e exp m n r cap ps h wide vs v peers tys rows i.
    let p = lh_derives e n r cap and sh = lh_shared ps vs v in
    let maj = lh_major_tel (EL i vs) (lh_width vs) and pair = EL i tys in
    oc_sizes k /\ lh_live k e y /\
    lh_pack_ok e exp m r cap ps h wide vs (lh_peers n v peers tys rows) /\ i < LENGTH vs
    ==> i < LENGTH tys /\ lh_stored_sig ps vs v r cap p i pair /\
      ?ds ts. FST pair = APPEND ds ts /\ p (lh_ctx sh) /\ p (lh_ctx ds) /\
        lh_align r cap p [] sh ds /\ lh_align r cap p sh maj ts /\
        lh_binders ds /\ LENGTH ds = LENGTH sh /\
        (!u. lh_fits k y r ds u ==>
          let xs = REVERSE (list_of_seq u (LENGTH ds)) and d = \i. lh_star k in
          lh_walk_fields k y r d sh xs (lh_row_values d xs) /\
          lh_fits k y r sh (lh_row_values d xs) /\
          (!j. j < LENGTH sh ==> lh_row_values d xs j = u j)) /\
        (!d xs u. lh_walk_fields k y r d ds xs u <=> lh_walk_fields k y r d sh xs u) /\
        (!d xs u. lh_fits k y r sh d ==>
           (lh_walk_fields k y r d ts xs u <=> lh_walk_fields k y r d maj xs u))`;
  lh_check "LH_PACK_TELESCOPE" LH_PACK_TELESCOPE
    `!k:num->A->bool w y e m r cap g es z a rho d u.
    lh_prepared e /\ lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders es /\ lh_has (lh_derives e m r cap) g (lh_close es z) a /\
    (!i. i < LENGTH g ==> d i = u i)
    ==> lh_parallel k w r d es y rho u es (\x. []:A list) (\x. [])`;
  lh_check "LH_PACK_PARAMETERS" LH_PACK_PARAMETERS
    `!k:num->A->bool w y e m r cap fs h rho d xs p.
    let ps = lh_pars (HD fs) in
    lh_prepared e /\ lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_check_families e m r cap fs ps h
    ==> (lh_walk_fields k y rho d ps xs p <=> lh_walk_fields k w r d ps xs p)`;
  lh_check "LH_PACK_SHARED" LH_PACK_SHARED
    `!k:num->A->bool w y e out exp m n r rho cap fs h wide vs v peers tys rows i.
    let ps = lh_pars (HD fs) in
    let p = lh_derives out n rho cap and sh = lh_shared ps vs v in
    let maj = lh_major_tel (EL i vs) (lh_width vs) and pair = EL i tys in
    oc_sizes k /\ lh_live k out y /\ lh_prepared e /\ lh_agrees (lh_vocab e) w y /\
    list_of_seq rho m = list_of_seq r m /\ lh_check_families e m r cap fs ps h /\
    lh_pack_ok out exp m rho cap ps h wide vs (lh_peers n v peers tys rows) /\ i < LENGTH vs
    ==> ?ds ts. FST pair = APPEND ds ts /\ lh_align rho cap p [] sh ds /\
      lh_align rho cap p sh maj ts /\ LENGTH ds = LENGTH sh /\
      !u. lh_fits k y rho ds u ==>
      let args = REVERSE (list_of_seq u (LENGTH ds)) and q = \i. lh_star k in
      ?xs ls d. args = APPEND xs ls /\ LENGTH xs = LENGTH ps /\
      lh_walk_fields k w r q ps xs d /\ d = lh_row_values q xs /\
      lh_fits k y rho sh (lh_row_values d ls) /\
      (!j. j < LENGTH sh ==> lh_row_values d ls j = u j) /\ LENGTH ls = lh_width vs /\
    (!i. i < LENGTH vs ==>
       ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
           EL i ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_motive vs v i))) /\
    (!j. j < LENGTH (lh_rows vs) ==>
       ?p. LENGTH p = LENGTH vs + j /\
           (!h. h < LENGTH vs + j ==> EL h p = EL h ls) /\
           EL (LENGTH vs + j) ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_method vs j)))`;;
