(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_CTOR_ENTRY; LH_FIELD_ENTRY; LH_WITH_CTORS;
     LH_CTOR_DATA; LH_CTOR_POSITION; LH_BLOCK_CTOR_SIGNATURE;
     LH_ISSUED_CTOR; LH_RECORD_CTOR_KEY; LH_ADVANCE_FIELD;
     LH_ADVANCE_CTOR; LH_ADVANCE_CTOR_OLD; LH_ISSUED_SUPPORT;
     LH_PUBLISHED_SITE; LH_PUBLISH_CTOR; LH_SIMPLE_PUBLISH_CTOR;
     LH_EARLIER_CTOR; LH_CTOR_DATA_STEP; LH_CTOR_USES;
     LH_BLOCK_CTOR_DATA] in
  if List.length results <> 19 || List.length (List.sort_uniq compare results) <> 19
  then failwith "stage 14 constructor_data inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 constructor_data result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_CTOR_POSITION" LH_CTOR_POSITION
    `!e fs f i g j.
    lh_fresh e (lh_names fs) /\ MEM f fs /\ i < LENGTH (lh_ctors f) /\
    MEM g fs /\ j < LENGTH (lh_ctors g) /\
    lh_cname (EL i (lh_ctors f)) = lh_cname (EL j (lh_ctors g))
    ==> f = g /\ i = j`;
  lh_check "LH_BLOCK_CTOR_SIGNATURE" LH_BLOCK_CTOR_SIGNATURE
    `!e m fs vs packs f c j t.
    lh_fresh e (lh_names fs) /\
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
    MEM f fs /\ MEM c (lh_ctors f)
    ==> (MEM (lh_sig (lh_cname c) j t) (lh_block_items m fs vs packs) <=>
         j = m /\ t = lh_con_type m f c)`;
  lh_check "LH_ISSUED_CTOR" LH_ISSUED_CTOR
    `!cap e a m fs ks hits wide vs packs f c.
    lh_step_check lh_catalog cap e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ MEM f fs /\ MEM c (lh_ctors f)
    ==> lh_fresh e [lh_cname c] /\
        (!j t. MEM (lh_sig (lh_cname c) j t) (lh_contribution a) <=>
               j = m /\ t = lh_con_type m f c)`;
  lh_check "LH_RECORD_CTOR_KEY" LH_RECORD_CTOR_KEY
    `!limit e a m fs ks hits wide vs packs f c ns.
    let b = lh_select_levels e a ns in
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ MEM f fs /\ MEM c (lh_ctors f) /\
    MEM (lh_checked (lh_cname c) ns) (lh_record_out e a)
    ==> MEM (lh_checked (lh_cname c) ns) (lh_contribution a) /\
        list_of_seq b m = ns /\
        lh_install e m b (lh_select_cap e a) fs ks hits wide vs packs (APPEND e (FST (SND a))) /\
        (!g. MEM g fs ==> MEM (lh_checked (lh_name g) ns) (lh_contribution a)) /\
        (!i t. MEM (lh_sig (lh_cname c) i t) (lh_record_out e a) ==>
               i = m /\ t = lh_con_type m f c) /\
        (!i t. MEM (lh_sig (lh_name f) i t) (lh_record_out e a) ==>
               i = m /\ t = lh_header f)`;
  lh_check "LH_ADVANCE_FIELD" LH_ADVANCE_FIELD
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs f i x.
    FST a = lh_inductives m fs ks hits wide vs packs /\ MEM f fs
    ==> lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a
          (lh_projection (lh_name f) i) [x] = lh_select_field k i x`;
  lh_check "LH_ADVANCE_CTOR" LH_ADVANCE_CTOR
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs f j ns.
    let b = lh_select_levels e a ns and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b (lh_select_cap e a) fs wide (lh_pars (HD fs)) h vs in
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_fresh e (lh_names fs) /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\
    MEM (lh_checked (lh_cname (EL j (lh_ctors f))) ns) (lh_contribution a)
    ==> lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a
          (lh_global (lh_cname (EL j (lh_ctors f))) ns) [] =
        lh_constructor k v m b h f j (EL j (lh_ctors f))`;
  lh_check "LH_ADVANCE_CTOR_OLD" LH_ADVANCE_CTOR_OLD
    `!k:num->A->bool raw next e w a m fs ks hits wide vs packs.
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_prepared e /\
    lh_fresh e (lh_names fs) /\ lh_agrees (lh_vocab e) w (next e w a)
    ==> lh_agrees (lh_vocab e) w
         (lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a)`;
  lh_check "LH_ISSUED_SUPPORT" LH_ISSUED_SUPPORT
    `!e a b m fs.
    (!f. MEM f fs ==> MEM (lh_checked (lh_name f) (list_of_seq b m)) (lh_contribution a))
    ==> lh_vocab (APPEND e (lh_permit b (lh_headers m fs))) SUBSET
        lh_vocab (lh_record_out e a)`;
  lh_check "LH_PUBLISHED_SITE" LH_PUBLISHED_SITE
    `!k:num->A->bool raw next limit e w a m fs ks hits wide vs packs f j c qs ds js ns.
    let b = lh_select_levels e a ns and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\ EL j (lh_ctors f) = lh_con c qs ds js /\
    MEM (lh_checked c ns) (lh_record_out e a) /\
    lh_owner_laws k w v m b ps h f
    ==> lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
        lh_vocab (APPEND e (lh_permit b (lh_headers m fs))) SUBSET lh_vocab (lh_record_out e a) /\
        list_of_seq b m = ns /\
        y (lh_global c ns) [] = lh_constructor k v m b h f j (lh_con c qs ds js) /\
        (!i t. MEM (lh_sig c i t) (lh_record_out e a) ==> i = m /\ t = lh_con_type m f (lh_con c qs ds js)) /\
        (!i t. MEM (lh_sig (lh_name f) i t) (lh_record_out e a) ==> i = m /\ t = lh_header f)`;
  lh_check "LH_PUBLISH_CTOR" LH_PUBLISH_CTOR
    `!k:num->A->bool raw next limit e w a m fs ks hits wide vs packs f j.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\
    (!ns. MEM (lh_checked (lh_cname (EL j (lh_ctors f))) ns) (lh_record_out e a) ==>
      let b = lh_select_levels e a ns and cap = lh_select_cap e a in
      let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
      let v = lh_root_table k w e m b cap fs wide ps h vs in
      lh_owner_laws k w v m b ps h f)
    ==> lh_keeps_ctor k (lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a)
          (lh_record_out e a) f j`;
  lh_check "LH_SIMPLE_PUBLISH_CTOR" LH_SIMPLE_PUBLISH_CTOR
    `!k:num->A->bool raw next limit history a m fs ks hits wide vs packs f j.
    let handler = lh_with_roots k (lh_with_ctors k next) in
    let e = lh_record_run [] history and w = lh_prefix_table k raw handler history in
    lh_prefix_ready k raw handler limit history /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\
    (!ns. MEM (lh_checked (lh_cname (EL j (lh_ctors f))) ns) (lh_record_out e a) /\
          lh_leval (lh_select_levels e a ns) (lh_height (HD fs)) = 0 ==> ks = [])
    ==> lh_keeps_ctor k (lh_advance k raw handler e w a) (lh_record_out e a) f j`;
  lh_check "LH_EARLIER_CTOR" LH_EARLIER_CTOR
    `!k:num->A->bool y z e out f.
    lh_prepared e /\ lh_indexed e /\ lh_same_keys e out /\
    lh_vocab e SUBSET lh_vocab out /\ lh_agrees (lh_vocab e) y z /\
    lh_ctor_data k y e /\ lh_listed e f
    ==> (!j. j < LENGTH (lh_ctors f) ==> lh_keeps_ctor k z out f j) /\
        (!i x. z (lh_projection (lh_name f) i) [x] = lh_select_field k i x)`;
  lh_check "LH_CTOR_DATA_STEP" LH_CTOR_DATA_STEP
    `!k:num->A->bool y z e a limit.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    lh_agrees (lh_vocab e) y z /\ lh_ctor_data k y e /\
    (!m fs ks hits wide vs packs f.
       FST a = lh_inductives m fs ks hits wide vs packs /\ MEM f fs ==>
       (!j. j < LENGTH (lh_ctors f) ==> lh_keeps_ctor k z (lh_record_out e a) f j) /\
       (!i x. z (lh_projection (lh_name f) i) [x] = lh_select_field k i x))
    ==> lh_ctor_data k z (lh_record_out e a)`;
  lh_check "LH_CTOR_USES" LH_CTOR_USES
    `!k:num->A->bool y z e m r cap.
    lh_prepared e /\ lh_indexed e /\ lh_ctor_data k y e /\ lh_agrees (lh_vocab e) y z
    ==> lh_record_cases k z e m r cap /\ lh_projection_table k z e m r cap /\
        lh_builds k z e m r cap /\ lh_unique_single e m r cap /\
        lh_installed_nodes k z e e m r cap`;
  lh_check "LH_BLOCK_CTOR_DATA" LH_BLOCK_CTOR_DATA
    `!k:num->A->bool raw next limit e w a m fs ks hits wide vs packs.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\
    (!f j ns. MEM f fs /\ j < LENGTH (lh_ctors f) /\
       MEM (lh_checked (lh_cname (EL j (lh_ctors f))) ns) (lh_record_out e a) ==>
      let b = lh_select_levels e a ns and cap = lh_select_cap e a in
      let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
      let v = lh_root_table k w e m b cap fs wide ps h vs in
      lh_owner_laws k w v m b ps h f)
    ==> let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
        lh_ctor_data k y (lh_record_out e a) /\ lh_agrees (lh_vocab e) w y`;;
