(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_CTOR_SITE; LH_SUPPLY_CLOSED; LH_WALK_VALID;
     LH_CLOSE_ACCESS; LH_CTOR_ACCESS; LH_WALK_TELESCOPE;
     LH_SITE_ACCESS; LH_SELECTED_HEIGHT; LH_CTOR_SUPPLY;
     LH_SITE_SATURATION; LH_SITE_PUBLIC; LH_SINGLE_SUBJECT] in
  if List.length results <> 12 || List.length (List.sort_uniq compare results) <> 12
  then failwith "stage 14 constructor_sites inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 constructor_sites result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_SUPPLY_CLOSED" LH_SUPPLY_CLOSED
    `!es k:num->A->bool w v r b d u us S t xs out.
    lh_binders es /\ LENGTH xs = LENGTH es /\
    lh_scope 0 (lh_close es t) /\ lh_uscope (LENGTH us) (lh_close es t) /\
    lh_reads S b (lh_close es t) /\ lh_agrees S v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    lh_supplied k w r d (lh_inst (lh_actuals us) (lh_close es t)) xs out
    ==> out = lh_open_many xs (lh_inst (lh_actuals us) t) /\
        ?y. lh_walk_fields k v b u es (MAP (lh_eval k w r d) xs) y /\
            lh_eval k w r d out = lh_eval k v b y t`;
  lh_check "LH_WALK_VALID" LH_WALK_VALID
    `!es k:num->A->bool w e m r cap g d ys u.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es /\ lh_fits k w r g d /\ lh_walk_fields k w r d es ys u
    ==> ALL (lh_valid k) ys /\ LENGTH ys = LENGTH es`;
  lh_check "LH_CLOSE_ACCESS" LH_CLOSE_ACCESS
    `!xs e m r cap g t.
    lh_prepared e /\ lh_binders xs /\
    lh_derives e m r cap (lh_ctx (APPEND g xs)) /\
    lh_scoped m (APPEND g xs) t /\ lh_reads (lh_vocab e) r t
    ==> lh_scoped m g (lh_close xs t) /\ lh_reads (lh_vocab e) r (lh_close xs t)`;
  lh_check "LH_CTOR_ACCESS" LH_CTOR_ACCESS
    `!e m r cap fs ps h f c qs ds js.
    lh_prepared e /\ lh_ctor_ok e m r cap fs ps h f (lh_con c qs ds js)
    ==> let a = lh_con_type m f (lh_con c qs ds js) in
        lh_scope 0 a /\ lh_uscope m a /\ lh_reads (lh_vocab e) r a`;
  lh_check "LH_WALK_TELESCOPE" LH_WALK_TELESCOPE
    `!es k:num->A->bool w v r b d u us S l s f vs ts ys p.
    let t = lh_close es (lh_call f vs ts) in
    lh_scope l t /\ lh_uscope (LENGTH us) t /\ lh_reads S b t /\
    lh_agrees S v w /\ list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    (!i. i < l ==> lh_eval k w r d (s i) = u i) /\
    lh_walk_fields k v b u es ys p
    ==> lh_telescope_values k w r d (lh_sub s (lh_inst (lh_actuals us) t)) ys`;
  lh_check "LH_SITE_ACCESS" LH_SITE_ACCESS
    `!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js.
    let env = APPEND e (lh_permit b (lh_headers m fs)) in
    let t = lh_close (APPEND qs ds) (lh_result_term m f ds js) in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js ==>
      lh_scope 0 t /\ lh_uscope m t /\ lh_reads (lh_vocab env) b t /\
      lh_binders (APPEND qs ds) /\ lh_n2 env m b cap [] (APPEND qs ds) /\
      LENGTH (lh_pars f) = LENGTH ps /\ LENGTH qs = LENGTH ps /\
      LENGTH js = LENGTH (lh_indices f) /\
      lh_lscope m (lh_height f) /\ lh_leval b (lh_height f) = lh_leval b h`;
  lh_check "LH_SELECTED_HEIGHT" LH_SELECTED_HEIGHT
    `!u us r b. lh_lscope (LENGTH us) u /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us
    ==> lh_leval r (lh_lsub (lh_actuals us) u) = lh_leval b u`;
  lh_check "LH_CTOR_SUPPLY" LH_CTOR_SUPPLY
    `!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d us xs ys t.
    let E = lh_eval k y r d in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ys = LENGTH ds /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)))
      (APPEND xs ys) t
    ==> ALL (lh_valid k) (MAP E ys) /\
        lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) = lh_leval b h /\
        ?u p. lh_walk_fields k v b (\i. lh_star k) qs (MAP E xs) u /\
              lh_walk_fields k v b u ds (MAP E ys) p /\
              E t = lh_eval k v b p (lh_result_term m f ds js)`;
  lh_check "LH_SITE_SATURATION" LH_SITE_SATURATION
    `!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d us xs ys t.
    let E = lh_eval k y r d and l = lh_leval b h in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ys = LENGTH ds /\
    y (lh_global c (list_of_seq b m)) [] =
      lh_constructor k v m b h f j (lh_con c qs ds js) /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)))
      (APPEND xs ys) t
    ==> ALL (lh_valid k) (MAP E ys) /\
        lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) = l /\
        E (lh_call c us (APPEND xs ys)) = lh_make k l (E t) j (MAP E ys) /\
        lh_make k l (E t) j (MAP E ys) IN lh_el k (E t) /\
        ?u p. lh_walk_fields k v b (\i. lh_star k) qs (MAP E xs) u /\
              lh_walk_fields k v b u ds (MAP E ys) p /\
              E t = lh_eval k v b p (lh_result_term m f ds js) /\
              lh_restored_fibre k l (lh_name f) (list_of_seq b m)
                (MAP E xs) (MAP (lh_eval k v b p) js)
                (lh_ctor_meanings k v b u f) (E t)`;
  lh_check "LH_SITE_PUBLIC" LH_SITE_PUBLIC
    `!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d us xs ys t.
    let E = lh_eval k y r d in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ys = LENGTH ds /\
    y (lh_global c (list_of_seq b m)) [] =
      lh_constructor k v m b h f j (lh_con c qs ds js) /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)))
      (APPEND xs ys) t
    ==> if lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) = 0
        then E (lh_call c us (APPEND xs ys)) = lh_star k
        else lh_public_node k (E (lh_call c us (APPEND xs ys))) (lh_name f) j (MAP E ys)`;
  lh_check "LH_SINGLE_SUBJECT" LH_SINGLE_SUBJECT
    `!k:num->A->bool w v y e m b cap fs ps h f c qs ds js xs u a ix z.
    lh_ctor_site k w v y e m b cap fs ps h f 0 c qs ds js /\
    lh_ctors f = [lh_con c qs ds js] /\
    lh_walk_fields k v b (\i. lh_star k) qs xs u /\
    lh_restored_fibre k (lh_leval b h) (lh_name f) (list_of_seq b m) xs ix
       (lh_ctor_meanings k v b u f) a /\ z IN lh_el k a
    ==> ?ys p. lh_walk_fields k v b u ds ys p /\
                MAP (lh_eval k v b p) js = ix /\
                ALL (lh_valid k) ys /\ LENGTH ys = LENGTH ds /\
                z = lh_make k (lh_leval b h) a 0 ys`;;
