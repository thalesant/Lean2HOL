(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_CONCRETE_HANDLER; LH_HISTORY_INV; LH_ACTIVE_PACK;
     LH_HISTORY_ALL_USES; LH_CONCRETE_PRESERVATION; LH_HISTORY_FACTS;
     LH_HISTORY_INV_ELIM; LH_ADMITTED_SOUND; LH_RETAINED_DEFINITIONS;
     LH_HISTORY_SCHEMES; LH_INSTALLED_BUILTINS; LH_PRIOR_USE_TRANSPORT;
     LH_HISTORY_TERMINAL; LH_HISTORY_CONSTRUCTORS; LH_HISTORY_INSTALLED_NODES;
     LH_HISTORY_DESIGNATION; LH_INSTALLED_PREDICATES; LH_HISTORY_GROUP;
     LH_HISTORY_CONSTRUCTOR_OUTPUT; LH_HISTORY_IH_SECTIONS; LH_ACTIVE_PACK_FACTS;
     LH_SEMANTIC_PEERS; LH_SKELETON_LIVE; LH_HISTORY_SHARED;
     LH_HISTORY_GENERATED_GROUP; LH_TEMPORARY_PEERS; LH_HISTORY_METHODS;
     LH_HISTORY_ACTIONS] in
  if List.length results <> 28 || List.length (List.sort_uniq compare results) <> 28
  then failwith "stage 14 history_interface inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 history_interface result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_HISTORY_ALL_USES" LH_HISTORY_ALL_USES
    `!k:num->A->bool raw cap xs a.
    let h = lh_concrete_handler k in
    let e = lh_record_run [] xs and w = lh_prefix_table k raw h xs in
    lh_arithmetic_prefix k raw h cap (APPEND xs [a]) /\ lh_live k e w /\
    ~lh_plain_record a
    ==> lh_extension_data k e w (lh_record_out e a) (lh_advance k raw h e w a)`;
  lh_check "LH_CONCRETE_PRESERVATION" LH_CONCRETE_PRESERVATION
    `!k:num->A->bool raw cap. oc_sizes k
    ==> lh_preserves_history k (lh_concrete_handler k) raw cap (lh_history_inv k raw cap)`;
  lh_check "LH_HISTORY_FACTS" LH_HISTORY_FACTS
    `!k:num->A->bool raw cap l.
    let h = lh_concrete_handler k in
    oc_sizes k /\ lh_program lh_catalog cap [] l /\ lh_ax k raw h [] (lh_initial k) l
    ==> lh_remaining k raw h [] (lh_initial k) l /\
        (!xs ys. l = APPEND xs ys ==>
          let e = lh_record_run [] xs and w = lh_prefix_table k raw h xs in
          lh_history_inv k raw cap xs e w /\ lh_agrees (lh_vocab e) w (lh_prefix_table k raw h l))`;
  lh_check "LH_HISTORY_INV_ELIM" LH_HISTORY_INV_ELIM
    `!k:num->A->bool raw cap xs e w. lh_history_inv k raw cap xs e w
    ==> oc_sizes k /\ lh_program lh_catalog cap [] xs /\ e = lh_record_run [] xs /\
        w = lh_prefix_table k raw (lh_concrete_handler k) xs /\
        lh_realized_prefix k raw (lh_concrete_handler k) cap xs /\
        lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
        lh_has_arithmetic k w e /\ lh_predicate_complete k w e /\
        (!u m r b. lh_agrees (lh_vocab e) w u ==>
           lh_installed_nodes k u e e m r b /\ lh_installed_peers k u e m r b) /\
        (!m r b g x y t. lh_derives e m r b (lh_eq g x y t) ==> lh_holds k w r g x y t)`;
  lh_check "LH_ADMITTED_SOUND" LH_ADMITTED_SOUND
    `!k:num->A->bool. oc_sizes k
    ==> !ds r cap e. lh_admitted lh_catalog r cap ds e
    ==> ?l. lh_archive lh_catalog r cap [] ds l /\ lh_program lh_catalog cap [] l /\
       e = lh_record_run [] l /\
       (!raw. lh_ax k raw (lh_concrete_handler k) [] (lh_initial k) l ==>
         let w = lh_prefix_table k raw (lh_concrete_handler k) l in
         lh_history_inv k raw cap l e w /\ lh_live k e w /\
         (!m s b g x y t. lh_derives e m s b (lh_eq g x y t) ==> lh_holds k w s g x y t) /\
         (!xs ys. l = APPEND xs ys ==>
            let u = lh_prefix_table k raw (lh_concrete_handler k) xs in
            lh_history_inv k raw cap xs (lh_record_run [] xs) u /\
            lh_agrees (lh_vocab (lh_record_run [] xs)) u w))`;
  lh_check "LH_RETAINED_DEFINITIONS" LH_RETAINED_DEFINITIONS
    `!k:num->A->bool raw limit xs e w u m r cap g c us a j b.
    lh_history_inv k raw limit xs e w /\ lh_agrees (lh_vocab e) w u /\
    lh_decl e m r cap c us a /\ MEM (lh_delta c j b) e
    ==> lh_scope 0 b /\ lh_uscope j b /\
        lh_reads (lh_vocab e) (lh_from_list (MAP (lh_leval r) us)) b /\
        lh_holds k u r g (lh_const_tm c us) (lh_inst (lh_actuals us) b) a`;
  lh_check "LH_HISTORY_SCHEMES" LH_HISTORY_SCHEMES
    `!k:num->A->bool raw cap xs e w u m r b.
    lh_history_inv k raw cap xs e w /\ lh_agrees (lh_vocab e) w u
    ==> lh_live k e u /\ ?q. lh_schemes k u e m r b q`;
  lh_check "LH_INSTALLED_BUILTINS" LH_INSTALLED_BUILTINS
    `!k:num->A->bool raw cap xs e w u m r b.
    lh_history_inv k raw cap xs e w /\ lh_agrees (lh_vocab e) w u
    ==> lh_q_domains k u e m r b /\ lh_has_arithmetic k w e /\
        ?q. lh_schemes k u e m r b q /\ lh_primitive_laws k u e m r b q`;
  lh_check "LH_PRIOR_USE_TRANSPORT" LH_PRIOR_USE_TRANSPORT
    `!k:num->A->bool raw cap xs e w u m r b.
    lh_history_inv k raw cap xs e w /\ lh_agrees (lh_vocab e) w u
    ==> lh_installed_nodes k u e e m r b /\ lh_installed_peers k u e m r b /\
        lh_q_domains k u e m r b /\ lh_live k e u /\
        (!z. (lh_static e z \/ (lh_same_keys e z /\ ~MEM lh_templates z))
              ==> lh_installed_nodes k u e z m r b)`;
  lh_check "LH_HISTORY_TERMINAL" LH_HISTORY_TERMINAL
    `!k:num->A->bool raw cap xs e w u out f.
    lh_history_inv k raw cap xs e w /\ lh_same_keys e out /\ lh_vocab e SUBSET lh_vocab out /\
    lh_agrees (lh_vocab e) w u /\ lh_listed e f
    ==> (!j. j < LENGTH (lh_ctors f) ==> lh_keeps_ctor k u out f j) /\
        (!i x. u (lh_projection (lh_name f) i) [x] = lh_select_field k i x)`;
  lh_check "LH_HISTORY_CONSTRUCTORS" LH_HISTORY_CONSTRUCTORS
    `!k:num->A->bool raw cap xs e w u m r b.
    lh_history_inv k raw cap xs e w /\ lh_agrees (lh_vocab e) w u
    ==> lh_ctor_data k u e /\ lh_record_cases k u e m r b /\ lh_projection_table k u e m r b /\
        lh_builds k u e m r b /\ lh_unique_single e m r b /\ lh_installed_nodes k u e e m r b`;
  lh_check "LH_HISTORY_INSTALLED_NODES" LH_HISTORY_INSTALLED_NODES
    `!k:num->A->bool raw cap xs public y u f j n r l us a.
    lh_history_inv k raw cap xs public y /\ lh_agrees (lh_vocab public) y u /\
    lh_listed public f /\ j < LENGTH (lh_ctors f) /\
    lh_decl public n r l (lh_cname (EL j (lh_ctors f))) us a
    ==> lh_installed_nodes k u public public n r l /\
        ?w v e m b bound fs ps h c qs ds js.
        EL j (lh_ctors f) = lh_con c qs ds js /\
        lh_ctor_site k w v u e m b bound fs ps h f j c qs ds js /\
        LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
        a = lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)) /\
        u (lh_global c (list_of_seq b m)) [] =
          lh_constructor k v m b h f j (lh_con c qs ds js) /\
        (!t. lh_decl public n r l (lh_name f) us t ==>
             t = lh_inst (lh_actuals us) (lh_header f))`;
  lh_check "LH_HISTORY_DESIGNATION" LH_HISTORY_DESIGNATION
    `!k:num->A->bool raw cap xs e w u i.
    let eqv = u (lh_global (lh_id_of e lh_r_identity) [i]) [] in
    let at_level = \a op. lh_app k (u (lh_global (lh_id_of e op) [i]) []) a in
    lh_history_inv k raw cap xs e w /\ lh_agrees (lh_vocab e) w u
    ==> lh_has_arithmetic k w e /\
        (lh_present e [lh_r_identity;lh_r_refl] /\
         MEM (lh_checked (lh_id_of e lh_r_identity) [i]) e
         ==> !a x z. a IN lh_class k i /\ x IN lh_el k a /\ z IN lh_el k a
             ==> lh_app k (lh_app k (lh_app k eqv a) x) z = lh_prp k (x = z)) /\
        (!a. lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
         MEM (lh_checked (lh_id_of e lh_r_list) [i]) e /\ a IN lh_class k (SUC i)
         ==> lh_list_model k i a (lh_id_of e lh_r_list)
            (at_level a lh_r_list) (at_level a lh_r_nil) (at_level a lh_r_cons))`;
  lh_check "LH_INSTALLED_PREDICATES" LH_INSTALLED_PREDICATES
    `!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs.
    lh_history_inv k raw limit history e w /\ FST a = lh_inductives m fs ks hits wide vs packs
    ==> lh_predicate_complete k w e /\
        lh_block_restored k w e a m fs ks hits wide vs /\
        lh_agrees (lh_vocab e) w (lh_combined_update k e w a)`;
  lh_check "LH_HISTORY_GROUP" LH_HISTORY_GROUP
    `!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs.
    let pub = lh_advance k raw (lh_concrete_handler k) e w a and env = lh_record_out e a in
    lh_history_inv k raw limit history e w /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs
    ==> lh_history_inv k raw limit (APPEND history [a]) env pub /\
        lh_extension_data k e w env pub /\ lh_live k env pub /\
        lh_indexed env /\ lh_same_keys e env /\ lh_ctor_data k pub env /\ lh_prior_uses k pub env /\
        (!caller n r cap. lh_agrees (lh_vocab env) pub caller ==>
          lh_installed_nodes k caller env env n r cap /\ lh_installed_peers k caller env n r cap)`;
  lh_check "LH_HISTORY_CONSTRUCTOR_OUTPUT" LH_HISTORY_CONSTRUCTOR_OUTPUT
    `!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s.
    let r = lh_select_levels e a (list_of_seq s m) and cap = lh_select_cap e a in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    lh_history_inv k raw limit history e w /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_backs e a s
    ==> lh_install e m r cap fs ks hits wide vs packs (APPEND e (FST (SND a))) /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
        ?q roots bundles.
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k w r d wide z ==>
       lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z) /\
    !xs d. lh_walk_fields k w r (\j. lh_star k) ps xs d ==>
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    !shape f. lh_applicable sys (shape,f) ==>
          let z = lh_shape_index k ev d (lh_row_index vs) result shape in
          let j = lh_row_number k shape and ys = lh_stored k ev d rows shape f F in
          let view = EL (lh_row_index vs j) vs in
          let a = lh_run_args k (lh_eval k y r d
            (lh_call (lh_cname (lh_row_ctor vs j)) (lh_levels view) (lh_fixed_args view))) ys in
          a = lh_make k (lh_leval r h) (public z) (lh_row_tag vs j) ys /\
          D z /\ j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys /\
          lh_out sys (shape,f) = (z,a) /\ a IN lh_el k (public z)`;
  lh_check "LH_HISTORY_IH_SECTIONS" LH_HISTORY_IH_SECTIONS
    `!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s.
    let r = lh_select_levels e a (list_of_seq s m) and cap = lh_select_cap e a in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    lh_history_inv k raw limit history e w /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_backs e a s
    ==> ?q roots bundles.
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k w r d wide z ==>
       lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z) /\
    !xs d rho j. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ list_of_seq rho m = list_of_seq r m ==>
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    !z. z IN lh_row_range vs ==>
      let ss = lh_row_shapes vs z in
      let ts = lh_children ss in
      ?level. !s f ls.
      let ys = lh_stored k ev d rows s f F and t = lh_shape_target k ev d rows s in
      let q = lh_row_values d (APPEND ls ys) in
      let hyp = \l. lh_ih (LENGTH ls) (LENGTH ss + l) (EL l ts) (EL (EL l ts) ss) in
      lh_applicable sys (s,f) /\ lh_row_number k s = z /\
      LENGTH vs <= LENGTH ls /\
      (!p. p IN lh_shape_ports k ev d rows s ==>
        lh_motive_code k ls (t p) (f p) IN lh_class k j)
      ==> (!l ih. l < LENGTH ts /\ LENGTH ih = l ==>
            lh_eval k y rho (lh_row_values q ih) (hyp l) IN lh_class k (level l)) /\
          (!a. (!p. p IN lh_shape_ports k ev d rows s ==>
                  a p IN lh_el k (lh_motive_code k ls (t p) (f p))) ==>
             let hs = lh_stored k ev d rows s a T in
             LENGTH hs = LENGTH ts /\
             lh_walk_fields k y rho q
               (list_of_seq (\l. lh_assume (hyp l)) (LENGTH ts))
               hs (lh_row_values q hs))`;
  lh_check "LH_ACTIVE_PACK_FACTS" LH_ACTIVE_PACK_FACTS
    `!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows.
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows
    ==> lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
        oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
        lh_ctor_data k w e /\ lh_prior_uses k w e /\
        FST a = lh_inductives m fs ks hits wide vs packs /\
        lh_agrees (lh_vocab e) w (lh_combined_update k e w a) /\
        MEM (lh_peers n l peers tys rows) packs /\
        lh_block_restored k w e a m fs ks hits wide vs`;
  lh_check "LH_SEMANTIC_PEERS" LH_SEMANTIC_PEERS
    `!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    let pub = lh_advance k raw
      (lh_concrete_handler k) e w a in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows
    ==> ?q roots bundles.
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f) /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w b (\j. lh_star k) ps xs d /\ lh_index_domain k w b d wide z ==>
       lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z)
    /\
    (!j. j < LENGTH (lh_rows vs) ==>
      let t = lh_row_body (lh_formals n) vs peers j in
      lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs j))) t /\
      lh_uscope n t /\ lh_reads (lh_vocab (lh_record_out e a)) (lh_from_list (list_of_seq r n)) t) /\
    !xs ls. let start = \j. lh_star k in
        LENGTH xs = LENGTH ps /\
        lh_walk_fields k y r start (lh_shared ps vs l) (APPEND xs ls) (lh_row_values start (APPEND xs ls))
        ==> let d = lh_row_values start xs in
            let exp = APPEND e (lh_permit b (lh_headers m wide)) in
            let pick = lh_pick_row e exp m b cap wide ps h vs and ev = lh_eval k w b in
            let slots = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
            let node = lh_compiled_node k w e m b cap wide ps h vs d in
            let sys = lh_compact_rules k ev d (lh_row_range vs) slots (lh_row_index vs) result node in
            let D = lh_index_domain k w b d wide in
            let goal = \w. lh_el k (lh_motive_code k ls (FST w) (SND w)) in
            let act = lh_run_method k ev d slots (\z. EL (LENGTH vs + z) ls) in
            let ans = lh_common_answer k w e m b cap wide ps h vs in
            lh_methods sys goal act /\ lh_compatible sys goal act /\
            lh_solves sys goal act (ans xs ls) /\
            (!q x. D q /\ x IN lh_fiber sys q ==>
              lh_peer_call_at k pub r peers (lh_formals n) (APPEND xs ls) q x = ans xs ls (q,x)) /\
            (!s f. lh_applicable sys (s,f) ==>
              let z = lh_row_number k s and ys = lh_stored k ev d slots s f F in
              let ss = lh_row_shapes vs z and E = lh_eval k pub r (lh_row_values d (APPEND ls ys)) in
              let q = FST (lh_out sys (s,f)) and x = SND (lh_out sys (s,f)) in
              z IN lh_row_range vs /\ LENGTH ss = LENGTH ys /\ D q /\ x IN lh_fiber sys q /\
              lh_written_at k tab b d wide vs q z ys /\
              lh_stored k ev d slots s (ans xs ls o lh_input_at sys (s,f)) T =
                MAP (\j. E (lh_recur_call (lh_formals n) vs peers (LENGTH ss) j (EL j ss))) (lh_children ss) /\
              lh_peer_call_at k pub r peers (lh_formals n) (APPEND xs ls) q x =
                E (lh_row_body (lh_formals n) vs peers z))`;
  lh_check "LH_SKELETON_LIVE" LH_SKELETON_LIVE
    `!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows
    ==> m <= n /\ list_of_seq r n = list_of_seq s n /\ list_of_seq b m = list_of_seq r m /\
        lh_pack_ok out (APPEND e (lh_permit r (lh_headers m wide))) m r cap ps h wide vs
          (lh_peers n l peers tys rows) /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
        lh_ctor_data k y out /\ lh_prior_uses k y out /\
        lh_extension_data k e w out y /\ lh_live k out y`;
  lh_check "LH_HISTORY_SHARED" LH_HISTORY_SHARED
    `!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows
    ==> ?q roots bundles.
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    !i. i < LENGTH vs ==>
    let sh = lh_shared ps vs l and p = lh_derives out n r cap in
    let maj = lh_major_tel (EL i vs) (lh_width vs) and pair = EL i tys in
?ds ts. FST pair = APPEND ds ts /\ lh_align r cap p [] sh ds /\
      lh_align r cap p sh maj ts /\ LENGTH ds = LENGTH sh /\
      !u. lh_fits k y r ds u ==>
      let args = REVERSE (list_of_seq u (LENGTH ds)) and start = \j. lh_star k in
      ?xs ls d. args = APPEND xs ls /\ LENGTH xs = LENGTH ps /\
        lh_walk_fields k w b start ps xs d /\ d = lh_row_values start xs /\
        lh_fits k y r sh (lh_row_values d ls) /\
        (!j. j < LENGTH sh ==> lh_row_values d ls j = u j) /\ LENGTH ls = lh_width vs /\
        (!i. i < LENGTH vs ==>
           ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
               EL i ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_motive vs l i))) /\
        (!j. j < LENGTH (lh_rows vs) ==>
           ?p. LENGTH p = LENGTH vs + j /\
               (!h. h < LENGTH vs + j ==> EL h p = EL h ls) /\
               EL (LENGTH vs + j) ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_method vs j))) /\
        let exp = APPEND e (lh_permit b (lh_headers m wide)) in
        let pick = lh_pick_row e exp m b cap wide ps h vs and ev = lh_eval k w b in
        let fields = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
        let node = lh_compiled_node k w e m b cap wide ps h vs d in
        let sys = lh_compact_rules k ev d (lh_row_range vs) fields (lh_row_index vs) result node in
        let D = lh_index_domain k w b d wide and public = lh_public_code k tab b d vs in
        (!z. D z ==> lh_el k (public z) = lh_fiber sys z /\
              !x. x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k (lh_leval r l)) /\
        (!s. s IN lh_shape_set k ev d (lh_row_range vs) fields ==>
             let z = lh_shape_index k ev d (lh_row_index vs) result s in
             D z /\ (!p. p IN lh_shape_ports k ev d fields s ==>
                          D (lh_shape_target k ev d fields s p)))`;
  lh_check "LH_HISTORY_GENERATED_GROUP" LH_HISTORY_GENERATED_GROUP
    `!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows i.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    let ans = lh_common_answer k w e m b cap wide ps h vs and start = \j. lh_star k in
    let op = lh_curried_peer k y r ps vs l i ans in
    let pub = lh_advance k raw
      (lh_concrete_handler k) e w a in
    let key = lh_global (EL i peers) (list_of_seq r n) and pair = EL i tys in
    let t = lh_close (FST pair) (SND pair) in
    let ty = lh_eval k y r start (lh_peer_type ps vs l i) in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows /\ i < LENGTH vs
    ==> pub key [] = op /\ op IN lh_el k ty /\
        ty = lh_eval k y r start t /\
        (!p. lh_meets k pub p (lh_value_req (EL i peers) (list_of_seq r n) t)) /\
        (!xs ls ix x.
          let d = lh_row_values start xs in
          LENGTH xs = LENGTH ps /\ LENGTH ls = lh_width vs /\
          lh_walk_fields k y r start (lh_shared ps vs l) (APPEND xs ls)
            (lh_row_values start (APPEND xs ls)) /\
          lh_walk_fields k y r d (lh_indices (lh_spec (EL i vs))) ix (lh_row_values d ix) /\
          x IN lh_el k (lh_public_code k y r d vs (i,ix))
          ==> lh_run_args k (pub key []) (APPEND (APPEND xs ls) (APPEND ix [x])) =
              ans xs ls ((i,ix),x))`;
  lh_check "LH_TEMPORARY_PEERS" LH_TEMPORARY_PEERS
    `!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    let pub = lh_advance k raw
      (lh_concrete_handler k) e w a in
    let gen = APPEND out (lh_permit r (lh_generated_sigs n ps vs l peers)) in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows
    ==> lh_live k gen pub /\
        (!j i c t ss rhs d.
          j < LENGTH (lh_rows vs) /\ EL j rows = (i,c,t,ss,rhs) /\
          lh_fits k pub r (APPEND (lh_shared ps vs l)
            (lh_tren (\a. lh_width vs + a) (lh_fields (lh_row_ctor vs j)))) d
          ==> t = j /\ lh_eval k pub r d (lh_row_body (lh_formals n) vs peers j) =
                      lh_eval k pub r d rhs)`;
  lh_check "LH_HISTORY_METHODS" LH_HISTORY_METHODS
    `!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows
    ==> !xs ls. let start = \j. lh_star k in
        LENGTH xs = LENGTH ps /\
        lh_walk_fields k y r start (lh_shared ps vs l) (APPEND xs ls) (lh_row_values start (APPEND xs ls))
        ==> let d = lh_row_values start xs in
            let exp = APPEND e (lh_permit b (lh_headers m wide)) in
            let pick = lh_pick_row e exp m b cap wide ps h vs and ev = lh_eval k w b in
            let slots = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
            let node = lh_compiled_node k w e m b cap wide ps h vs d in
            let sys = lh_compact_rules k ev d (lh_row_range vs) slots (lh_row_index vs) result node in
            let goal = \w. lh_el k (lh_motive_code k ls (FST w) (SND w)) in
            let act = lh_run_method k ev d slots (\z. EL (LENGTH vs + z) ls) in
            let ans = lh_common_answer k w e m b cap wide ps h vs in
            lh_methods sys goal act /\ lh_compatible sys goal act /\
            lh_solves sys goal act (ans xs ls)`;
  lh_check "LH_HISTORY_ACTIONS" LH_HISTORY_ACTIONS
    `!k:num->A->bool raw limit l.
    let handler = lh_concrete_handler k in
    let public = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    let N = lh_role_mask k v public and J = lh_projection_tag public in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ax k raw handler [] (lh_initial k) l
    ==> ?P. lh_frozen_bank k v public P /\
        !xs ys w m r cap wide c ns note.
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let G = lh_overlay P wide (lh_global c ns) note in
    l = APPEND xs ys /\
    lh_fresh old (lh_names wide) /\ ~lh_named old c /\
    lh_agrees (lh_vocab old) y w /\ lh_live k e w
    ==> lh_agrees (lh_vocab old) v w /\ (!z. z IN lh_vocab old ==> G z = P z) /\
        (!n h vs peers rows i ls. MEM (lh_group n h vs peers rows) e /\ i < LENGTH peers
           ==> G (lh_global (EL i peers) ls) = lh_public_instructions k v public n h vs peers i ls P) /\
        lh_projection_calls k w old e m r cap N J G /\
        (!ctx d. lh_fits k w r ctx d ==> lh_quot_observers k w e m r cap ctx N G d) /\
        (!ctx d h. lh_binders ctx /\ lh_fits k w r ctx d /\ (!i. lh_admissible N (d i) (h i)) /\
            lh_peer_installed k w e m r cap ctx N J G d h
          ==> lh_watch k w e m r cap ctx N J G d h)`;;
