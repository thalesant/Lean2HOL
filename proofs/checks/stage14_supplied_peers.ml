(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_STORED_WALK; LH_SUPPLIED_PEER_ARGUMENTS; LH_SUPPLIED_PEER;
     LH_OPENED_VECTOR; LH_PREFIX_STACK; LH_SITE_SUPPLIED_MEANING;
     LH_SUPPLIED_MEANING; LH_SUPPLIED_LEVELS; LH_SUPPLIED_SPECIAL;
     LH_SUPPLIED_VIEW; LH_SUPPLIED_RESULT; LH_OPENED_SUPPORT;
     LH_SUPPLIED_RECURSION; LH_SUPPLIED_METHOD] in
  if List.length results <> 14 || List.length (List.sort_uniq compare results) <> 14
  then failwith "stage 14 supplied_peers inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 supplied_peers result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_STORED_WALK" LH_STORED_WALK
    `!k:num->A->bool y e rho cap ps vs l i pair w r u us args t.
    oc_sizes k /\ lh_live k e y /\ lh_agrees (lh_vocab e) y w /\
    lh_stored_sig ps vs l rho cap (lh_derives e (LENGTH us) rho cap) i pair /\
    list_of_seq rho (LENGTH us) = MAP (lh_leval r) us /\
    LENGTH args = LENGTH (lh_peer_tel ps vs l i) /\
    lh_supplied k w r u (lh_inst (lh_actuals us) (lh_close (FST pair) (SND pair))) args t
    ==> ?d. lh_walk_fields k y rho (\j. lh_star k) (lh_peer_tel ps vs l i)
              (MAP (lh_eval k w r u) args) d`;
  lh_check "LH_SUPPLIED_PEER_ARGUMENTS" LH_SUPPLIED_PEER_ARGUMENTS
    `!k:num->A->bool y e rho cap ps vs l i pair w r u us xs ls ix z t.
    let ev = lh_eval k w r u and start = \j. lh_star k in
    let d = lh_row_values start (MAP ev xs) in
    oc_sizes k /\ lh_live k e y /\ lh_agrees (lh_vocab e) y w /\
    lh_stored_sig ps vs l rho cap (lh_derives e (LENGTH us) rho cap) i pair /\
    list_of_seq rho (LENGTH us) = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH ps /\ LENGTH ls = lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs))) /\
    lh_supplied k w r u (lh_inst (lh_actuals us) (lh_close (FST pair) (SND pair)))
      (lh_recur_args xs ls ix z) t
    ==> lh_walk_fields k y rho start (lh_shared ps vs l) (APPEND (MAP ev xs) (MAP ev ls))
          (lh_row_values start (APPEND (MAP ev xs) (MAP ev ls))) /\
        lh_walk_fields k y rho d (lh_indices (lh_spec (EL i vs))) (MAP ev ix)
          (lh_row_values d (MAP ev ix)) /\
        ev z IN lh_el k (lh_public_code k y rho d vs (i,MAP ev ix))`;
  lh_check "LH_SUPPLIED_PEER" LH_SUPPLIED_PEER
    `!k:num->A->bool y e rho cap ps vs l i pair w r u us xs ls ix z t
           public m limit peers n bodies pub ans.
    let ev = lh_eval k w r u and start = \j. lh_star k in
    let prefix = APPEND (MAP ev xs) (MAP ev ls) in
    oc_sizes k /\ lh_live k e y /\ lh_agrees (lh_vocab e) y w /\
    lh_peer_at public m r limit n l vs peers bodies i us xs ls ix /\
    lh_supplied_prefix k w public m r limit u (EL i peers) us (lh_recur_args xs ls ix z) t /\
    (!n' b. MEM (lh_sig (EL i peers) n' b) public ==>
            b = lh_close (FST pair) (SND pair)) /\
    lh_stored_sig ps vs l rho cap (lh_derives e n rho cap) i pair /\
    lh_pcount vs = LENGTH ps /\ list_of_seq rho n = MAP (lh_leval r) us /\
    w (lh_global (EL i peers) (list_of_seq rho n)) [] =
      pub (lh_global (EL i peers) (list_of_seq rho n)) [] /\
    lh_legal_peer_calls k y pub rho ps vs l peers (lh_formals n) ans
    ==> lh_walk_fields k y rho start (lh_shared ps vs l) prefix (lh_row_values start prefix) /\
        ev (lh_call (EL i peers) us (lh_recur_args xs ls ix z)) =
          ans (MAP ev xs) (MAP ev ls) ((i,MAP ev ix),ev z)`;
  lh_check "LH_OPENED_VECTOR" LH_OPENED_VECTOR
    `!k:num->A->bool w r u us xs ts.
    let ev = lh_eval k w r u in
    MAP ev (MAP (lh_open_many xs o lh_inst (lh_actuals us)) ts) =
    MAP (lh_eval k w (lh_leval r o lh_actuals us) (lh_row_values u (MAP ev xs))) ts`;
  lh_check "LH_PREFIX_STACK" LH_PREFIX_STACK
    `!k:num->A->bool w r u xs vs d.
    MAP (lh_eval k w r u) xs = vs ==>
    !i. i < LENGTH xs ==> (lh_eval k w r u o lh_feed lh_var xs) i = lh_row_values d vs i`;
  lh_check "LH_SITE_SUPPLIED_MEANING" LH_SITE_SUPPLIED_MEANING
    `!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d us xs ys t rho u.
    let ev = lh_eval k y r d in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ys = LENGTH ds /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)))
      (APPEND xs ys) t /\
    list_of_seq rho m = MAP (lh_leval r) us /\
    (!i. i < LENGTH xs ==> u i = lh_row_values d (MAP ev xs) i)
    ==> lh_binders ds /\
        ?ix. SND (lh_ctor_meaning k y rho u (EL j (lh_ctors f))) ix (MAP ev ys)`;
  lh_check "LH_SUPPLIED_MEANING" LH_SUPPLIED_MEANING
    `!k:num->A->bool y public f j n r cap d us xs ys t rho u.
    let ev = lh_eval k y r d and c = EL j (lh_ctors f) in
    ~MEM lh_templates public /\ lh_keeps_ctor k y public f j /\
    lh_supplied_prefix k y public n r cap d (lh_cname c) us (APPEND xs ys) t /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ys = LENGTH (lh_fields c) /\
    list_of_seq rho (LENGTH us) = MAP (lh_leval r) us /\
    (!i. i < LENGTH xs ==> u i = lh_row_values d (MAP ev xs) i)
    ==> lh_binders (lh_fields c) /\
        ?ix. SND (lh_ctor_meaning k y rho u c) ix (MAP ev ys)`;
  lh_check "LH_SUPPLIED_LEVELS" LH_SUPPLIED_LEVELS
    `!vs us r lvs. ALL2 lh_lequiv vs (MAP (lh_lsub (lh_actuals us)) lvs) ==>
    LENGTH vs = LENGTH lvs /\
    MAP (lh_leval r) vs = MAP (lh_leval (lh_leval r o lh_actuals us)) lvs`;
  lh_check "LH_SUPPLIED_SPECIAL" LH_SUPPLIED_SPECIAL
    `!k:num->A->bool y public f j n r cap d us xs ys t rho u ps ls args.
    let ev = lh_eval k y r d and a = EL j (lh_ctors f) in
    let c = lh_special_ctor ps ls args a in
    ~MEM lh_templates public /\ lh_keeps_ctor k y public f j /\
    lh_supplied_prefix k y public n r cap d (lh_cname c) us (APPEND xs ys) t /\
    LENGTH args = LENGTH (lh_pars f) /\ LENGTH ys = LENGTH (lh_fields c) /\
    LENGTH us = LENGTH ls /\ MAP (lh_leval r) us = MAP (lh_leval rho) ls /\
    MAP ev xs = MAP (lh_eval k y rho u) args
    ==> ?ix. SND (lh_ctor_meaning k y rho u c) ix (MAP ev ys)`;
  lh_check "LH_SUPPLIED_VIEW" LH_SUPPLIED_VIEW
    `!k:num->A->bool y public n r cap d us ps xs vs' qs t a m pars j.
    let ev = lh_eval k y r d and rho = lh_leval r o lh_actuals us in
    let u = lh_row_values d (MAP ev ps) and f = lh_owner a in
    let c = EL j (lh_ctors (lh_spec a)) in
    ~MEM lh_templates public /\ lh_keeps_ctor k y public f j /\
    (lh_original_view m pars f a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) f) /\
    j < LENGTH (lh_ctors f) /\ LENGTH ps = LENGTH pars /\
    LENGTH (lh_fixed_args a) = LENGTH (lh_pars f) /\
    ALL2 lh_lequiv vs' (MAP (lh_lsub (lh_actuals us)) (lh_levels a)) /\
    MAP ev qs = MAP ev (MAP (lh_open_many ps o lh_inst (lh_actuals us)) (lh_fixed_args a)) /\
    LENGTH xs = LENGTH (lh_fields c) /\
    lh_supplied_prefix k y public n r cap d (lh_cname c) vs' (APPEND qs xs) t
    ==> ?ix. SND (lh_ctor_meaning k y rho u c) ix (MAP ev xs)`;
  lh_check "LH_SUPPLIED_RESULT" LH_SUPPLIED_RESULT
    `!k:num->A->bool y r d us ps xs js c.
    let ev = lh_eval k y r d and rho = lh_leval r o lh_actuals us in
    let u = lh_row_values d (MAP ev ps) in
    (?ix. SND (lh_ctor_meaning k y rho u c) ix (MAP ev xs)) /\
    MAP ev js = MAP ev (MAP (lh_open_many (APPEND ps xs) o lh_inst (lh_actuals us)) (lh_results c))
    ==> SND (lh_ctor_meaning k y rho u c) (MAP ev js) (MAP ev xs)`;
  lh_check "LH_OPENED_SUPPORT" LH_OPENED_SUPPORT
    `!k:num->A->bool w r u us xs ts y rho d S n h.
    let ev = lh_eval k w r u in
    ALL (lh_scope h) ts /\ ALL (lh_uscope n) ts /\
    ALL (lh_reads S (lh_from_list (list_of_seq rho n))) ts /\
    lh_agrees S y w /\ LENGTH xs = h /\ LENGTH us = n /\
    list_of_seq rho n = MAP (lh_leval r) us
    ==> MAP ev (MAP (lh_open_many xs o lh_inst (lh_actuals us)) ts) =
        MAP (lh_eval k y rho (lh_row_values d (MAP ev xs))) ts`;
  lh_check "LH_SUPPLIED_RECURSION" LH_SUPPLIED_RECURSION
    `!k:num->A->bool w r u us ps ls xs y rho d S n vs peers j.
    let ev = lh_eval k w r u and ss = lh_row_shapes vs j in
    let t = lh_row_body (lh_formals n) vs peers j in
    let E = lh_eval k y rho
      (lh_row_values (lh_row_values d (MAP ev ps)) (APPEND (MAP ev ls) (MAP ev xs))) in
    lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs j))) t /\
    lh_uscope n t /\ lh_reads S (lh_from_list (list_of_seq rho n)) t /\
    lh_agrees S y w /\ LENGTH ps = lh_pcount vs /\ LENGTH ls = lh_width vs /\
    LENGTH xs = LENGTH (lh_fields (lh_row_ctor vs j)) /\ LENGTH us = n /\
    list_of_seq rho n = MAP (lh_leval r) us
    ==> MAP ev (lh_row_args vs peers n j ps ls xs us) =
        MAP (\i. E (lh_recur_call (lh_formals n) vs peers (LENGTH ss) i (EL i ss)))
            (lh_children ss)`;
  lh_check "LH_SUPPLIED_METHOD" LH_SUPPLIED_METHOD
    `!ev:lh_term->A vs ls j.
    j < LENGTH (lh_rows vs) /\ LENGTH ls = lh_width vs ==>
    EL (LENGTH vs + j) (MAP ev ls) = ev (EL (LENGTH (lh_rows vs) - SUC j) (REVERSE ls))`;;
