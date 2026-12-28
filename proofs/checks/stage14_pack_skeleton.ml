(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PRIOR_USES; LH_OLD_SUPPLIES; LH_OLD_GROUP;
     LH_UNCHANGED_ROLES; LH_OLD_QUOT; LH_OLD_PRIMITIVES;
     LH_PRIOR_EXTENSION; LH_CTOR_EXTENSION; LH_KEPT_EXPORT;
     LH_SKELETON_KEYS; LH_SKELETON_EXPORT; LH_SKELETON_VALUES;
     LH_SKELETON_EXTENSION; LH_SKELETON_SIGNATURES; LH_SKELETON_SUPPORT;
     LH_SKELETON_DATA; LH_BASE_TABLE; LH_EQUAL_GRANTS;
     LH_SKELETON_TUPLE; LH_BASE_SKELETON; LH_PACK_SKELETON;
     LH_SIMPLE_BASE_OWNERS] in
  if List.length results <> 22 || List.length (List.sort_uniq compare results) <> 22
  then failwith "stage 14 pack_skeleton inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 pack_skeleton result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_OLD_SUPPLIES" LH_OLD_SUPPLIES
    `!k:num->A->bool w e out m r cap d c us xs t.
    lh_same_keys e out /\ ~MEM lh_templates out /\ lh_named e c /\
    lh_supplied_prefix k w out m r cap d c us xs t
    ==> lh_supplied_prefix k w e m r cap d c us xs t`;
  lh_check "LH_OLD_GROUP" LH_OLD_GROUP
    `!k:num->A->bool w e out m r cap.
    lh_register e /\ lh_indexed e /\ lh_same_keys e out /\ ~MEM lh_templates out /\
    lh_installed_peers k w e m r cap /\
    (!n l vs peers bodies. MEM (lh_group n l vs peers bodies) out ==>
                           MEM (lh_group n l vs peers bodies) e)
    ==> lh_installed_peers k w out m r cap`;
  lh_check "LH_UNCHANGED_ROLES" LH_UNCHANGED_ROLES
    `!e out. (!op c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e)
    ==> lh_id_of out = lh_id_of e /\ lh_present out = lh_present e /\
        lh_qmajor out = lh_qmajor e`;
  lh_check "LH_OLD_QUOT" LH_OLD_QUOT
    `!k:num->A->bool w e out m r cap.
    lh_bound_names e /\ lh_same_keys e out /\ ~MEM lh_templates out /\
    (!op c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e) /\
    lh_q_domains k w e m r cap
    ==> lh_q_domains k w out m r cap`;
  lh_check "LH_OLD_PRIMITIVES" LH_OLD_PRIMITIVES
    `!k:num->A->bool w y e out m r cap.
    lh_bound_names e /\ lh_same_keys e out /\ ~MEM lh_templates out /\
    (!op c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e) /\
    lh_agrees (lh_vocab e) w y /\ lh_primitives_ready k w e m r cap /\
    lh_q_domains k y e m r cap
    ==> lh_primitives_ready k y out m r cap`;
  lh_check "LH_PRIOR_EXTENSION" LH_PRIOR_EXTENSION
    `!k:num->A->bool w y e out.
    lh_prepared e /\ lh_indexed e /\ lh_prepared out /\ lh_same_keys e out /\
    lh_vocab e SUBSET lh_vocab out /\ lh_agrees (lh_vocab e) w y /\
    (!op c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e) /\
    (!n l vs peers bodies. MEM (lh_group n l vs peers bodies) out ==>
                           MEM (lh_group n l vs peers bodies) e) /\
    lh_prior_uses k w e
    ==> lh_prior_uses k y out`;
  lh_check "LH_CTOR_EXTENSION" LH_CTOR_EXTENSION
    `!k:num->A->bool w y e out.
    lh_prepared out /\ lh_indexed out /\ lh_agrees (lh_vocab e) w y /\
    (!j r. lh_export out j /\ ~lh_export e j ==> lh_meets k y r j) /\
    lh_ctor_data k y out /\ lh_prior_uses k y out
    ==> lh_extension_data k e w out y`;
  lh_check "LH_KEPT_EXPORT" LH_KEPT_EXPORT
    `!k:num->A->bool y public f j ns n a r.
    let c = lh_cname (EL j (lh_ctors f)) in
    lh_keeps_ctor k y public f j /\ MEM (lh_sig c n a) public /\
    MEM (lh_checked c ns) public
    ==> lh_meets k y r (lh_value_req c ns a)`;
  lh_check "LH_SKELETON_KEYS" LH_SKELETON_KEYS
    `!e m b fs vs.
    let out = APPEND e (lh_permit b (lh_skeleton m fs vs)) in
    lh_indexed e /\ lh_fresh e (lh_names fs)
    ==> lh_indexed out /\ lh_same_keys e out /\
        (!op c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e) /\
        (!n l us peers rows. MEM (lh_group n l us peers rows) out ==>
                             MEM (lh_group n l us peers rows) e) /\
        (!f. lh_listed out f <=> lh_listed e f \/ MEM f fs)`;
  lh_check "LH_SKELETON_EXPORT" LH_SKELETON_EXPORT
    `!e m b fs vs j.
    lh_bound_names e /\ lh_fresh e (lh_names fs) /\
    lh_export (APPEND e (lh_permit b (lh_skeleton m fs vs))) j /\ ~lh_export e j
    ==> ?c a. MEM (lh_sig c m a) (lh_skeleton m fs vs) /\
              j = lh_value_req c (list_of_seq b m) a`;
  lh_check "LH_SKELETON_VALUES" LH_SKELETON_VALUES
    `!k:num->A->bool e m b fs vs v y j r.
    let root = APPEND e (lh_permit b (lh_headers m fs)) in
    let out = APPEND e (lh_permit b (lh_skeleton m fs vs)) in
    lh_bound_names e /\ lh_fresh e (lh_names fs) /\
    lh_live k root v /\ lh_agrees (lh_vocab root) v y /\
    lh_ctor_data k y out /\ lh_export out j /\ ~lh_export e j
    ==> lh_meets k y r j`;
  lh_check "LH_SKELETON_EXTENSION" LH_SKELETON_EXTENSION
    `!k:num->A->bool e m b cap fs ps h vs w v y.
    let root = APPEND e (lh_permit b (lh_headers m fs)) in
    let out = APPEND e (lh_permit b (lh_skeleton m fs vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_prior_uses k w e /\
    lh_check_families e m b cap fs ps h /\
    lh_live k root v /\ lh_agrees (lh_vocab e) w v /\
    lh_agrees (lh_vocab root) v y /\ lh_ctor_data k y out
    ==> lh_prior_uses k y out /\ lh_extension_data k e w out y /\ lh_live k out y`;
  lh_check "LH_SKELETON_SIGNATURES" LH_SKELETON_SIGNATURES
    `!e m b fs vs f c.
    let out = APPEND e (lh_permit b (lh_skeleton m fs vs)) in
    lh_prepared e /\ lh_fresh e (lh_names fs) /\ MEM f fs /\ MEM c (lh_ctors f)
    ==> (!i t. MEM (lh_sig (lh_cname c) i t) out <=> i = m /\ t = lh_con_type m f c) /\
        (!i t. MEM (lh_sig (lh_name f) i t) out <=> i = m /\ t = lh_header f) /\
        (!ns. MEM (lh_checked (lh_cname c) ns) out ==> list_of_seq b m = ns)`;
  lh_check "LH_SKELETON_SUPPORT" LH_SKELETON_SUPPORT
    `!e m b fs vs. lh_vocab (APPEND e (lh_permit b (lh_headers m fs))) SUBSET
        lh_vocab (APPEND e (lh_permit b (lh_skeleton m fs vs)))`;
  lh_check "LH_SKELETON_DATA" LH_SKELETON_DATA
    `!k:num->A->bool e m b cap fs ps h vs w v y.
    let root = APPEND e (lh_permit b (lh_headers m fs)) in
    let out = APPEND e (lh_permit b (lh_skeleton m fs vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_check_families e m b cap fs ps h /\ lh_live k root v /\
    lh_agrees (lh_vocab e) w v /\ lh_agrees (lh_vocab e) w y /\ lh_agrees (lh_vocab root) v y /\
    (!f. MEM f fs ==>
       lh_owner_laws k w v m b ps h f /\
       (!j. j < LENGTH (lh_ctors f) ==>
            y (lh_global (lh_cname (EL j (lh_ctors f))) (list_of_seq b m)) [] =
              lh_constructor k v m b h f j (EL j (lh_ctors f))) /\
       (!i x. y (lh_projection (lh_name f) i) [x] = lh_select_field k i x))
    ==> lh_ctor_data k y out`;
  lh_check "LH_BASE_TABLE" LH_BASE_TABLE
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs s.
    let b = lh_select_levels e a (list_of_seq s m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a)
    ==> lh_install e m b cap fs ks hits wide vs packs (APPEND e (FST (SND a))) /\
        list_of_seq b m = list_of_seq s m /\
        lh_agrees (lh_vocab e) w y /\ lh_agrees (lh_vocab e) w v /\
        lh_live k (APPEND e (lh_permit b (lh_headers m fs))) v /\
        lh_agrees (lh_vocab (APPEND e (lh_permit b (lh_headers m fs)))) v y /\
        (!f. MEM f fs ==>
         (!j. j < LENGTH (lh_ctors f) ==>
            y (lh_global (lh_cname (EL j (lh_ctors f))) (list_of_seq b m)) [] =
              lh_constructor k v m b h f j (EL j (lh_ctors f))) /\
         (!i x. y (lh_projection (lh_name f) i) [x] = lh_select_field k i x))`;
  lh_check "LH_EQUAL_GRANTS" LH_EQUAL_GRANTS
    `!items b s.
    (!i. MEM i items ==> lh_grant b i = lh_grant s i)
    ==> lh_permit b items = lh_permit s items`;
  lh_check "LH_SKELETON_TUPLE" LH_SKELETON_TUPLE
    `!b s m fs vs. list_of_seq b m = list_of_seq s m ==>
    lh_permit b (lh_skeleton m fs vs) = lh_permit s (lh_skeleton m fs vs) /\
    lh_permit b (lh_headers m fs) = lh_permit s (lh_headers m fs)`;
  lh_check "LH_BASE_SKELETON" LH_BASE_SKELETON
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs s.
    let b = lh_select_levels e a (list_of_seq s m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let out = APPEND e (lh_permit s (lh_skeleton m fs vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f)
    ==> lh_agrees (lh_vocab (APPEND e (lh_permit s (lh_headers m fs)))) v y /\
        lh_ctor_data k y out /\ lh_prior_uses k y out /\
        lh_extension_data k e w out y /\ lh_live k out y`;
  lh_check "LH_PACK_SKELETON" LH_PACK_SKELETON
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    MEM (lh_peers n l peers tys rows) packs /\
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f)
    ==> m <= n /\ list_of_seq r n = list_of_seq s n /\ list_of_seq b m = list_of_seq r m /\
        lh_pack_ok out (APPEND e (lh_permit r (lh_headers m wide))) m r cap ps h wide vs
          (lh_peers n l peers tys rows) /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
        lh_ctor_data k y out /\ lh_prior_uses k y out /\
        lh_extension_data k e w out y /\ lh_live k out y`;
  lh_check "LH_SIMPLE_BASE_OWNERS" LH_SIMPLE_BASE_OWNERS
    `!k:num->A->bool raw next limit history a m fs ks hits wide vs packs s.
    let handler = lh_with_roots k (lh_with_ctors k next) in
    let e = lh_record_run [] history and w = lh_prefix_table k raw handler history in
    let b = lh_select_levels e a (list_of_seq s m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    lh_prefix_ready k raw handler limit history /\ lh_backs e a s /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ (lh_leval b h = 0 ==> ks = [])
    ==> !f. MEM f fs ==> lh_owner_laws k w v m b ps h f`;;
