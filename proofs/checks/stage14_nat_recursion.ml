(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_NAT_FAMILY; LH_NAT_VIEW; LH_NAT_SIGNATURE;
     LH_SUPPLIED_COMPUTATION; LH_SUPPLY_STORED; LH_NAT_METHOD_CLOSURE;
     LH_NAT_METHOD_WALK; LH_NAT_ZERO_CALL; LH_NAT_SUCCESSOR_CALL;
     LH_NAT_HEADER_AGREEMENT; LH_NAT_SUPPLY; LH_COORD_SUCCESSORS;
     LH_CONSTANT_ROWS; LH_NAT_SIGNATURE_ROWS; LH_BLOCK_AT_RANK;
     LH_GROUP_SIZE_TX; LH_RECORD_GROUP_SIZE; LH_NAT_ROLE_TX;
     LH_NAT_REGISTRATION; LH_HEADER_PATH; LH_SUCCESSOR_EXPOSE;
     LH_SUCCESSOR_SHAPES; LH_NAT_EXPANDS; LH_SINGLE_VIEW_OWNER;
     LH_NAT_WIDE; LH_NAT_RECORD; LH_SINGLE_PEER_KEY;
     LH_RETAIN_PEER_SKELETON; LH_NAT_VOCAB; LH_NAT_SIGNATURE_AT;
     LH_HISTORY_NAT_SIGNATURE; LH_BLOCK_GRANT_SIGNATURE; LH_NAT_DECLARATIONS;
     LH_HISTORY_NUM_REC; LH_HISTORY_CATALOG_COMPATIBLE] in
  if List.length results <> 35 || List.length (List.sort_uniq compare results) <> 35
  then failwith "stage 14 nat_recursion inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 nat_recursion result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_SUPPLIED_COMPUTATION" LH_SUPPLIED_COMPUTATION
    `!k:num->A->bool w e m r cap u n l vs peers bodies i us ps ls js j idx a c s vs' qs xs
     z carrier ca b t' ra.
    let ev = lh_eval k w r u in
    lh_installed_peers k w e m r cap /\
    lh_peer_at e m r cap n l vs peers bodies i us ps ls js /\
    ra = lh_recur_args ps ls js z /\
    lh_supplied_prefix k w e m r cap u (EL i peers) us ra t' /\
    lh_row_at vs i j idx /\ a = EL i vs /\ c = lh_row_ctor vs j /\
    s = lh_actuals us /\ ALL2 lh_lequiv vs' (MAP (lh_lsub s) (lh_levels a)) /\
    MAP ev qs = MAP ev (MAP (lh_open_many ps o lh_inst s) (lh_fixed_args a)) /\
    LENGTH xs = LENGTH (lh_fields c) /\
    MAP ev js = MAP ev (MAP (lh_open_many (APPEND ps xs) o lh_inst s) (lh_results c)) /\
    carrier = lh_call (lh_name (lh_owner a)) vs' (APPEND qs js) /\
    ca = APPEND qs xs /\ z = lh_call (lh_cname c) vs' ca /\
    lh_supplied_prefix k w e m r cap u (lh_cname c) vs' ca b /\
    ev z IN lh_el k (ev carrier)
    ==> ev (lh_call (EL i peers) us ra) =
        lh_run_args k (ev (EL (LENGTH (lh_rows vs) - SUC j) (REVERSE ls)))
          (APPEND (MAP ev xs) (MAP ev (lh_row_args vs peers n j ps ls xs us)))`;
  lh_check "LH_SUPPLY_STORED" LH_SUPPLY_STORED
    `!k:num->A->bool y e rho cap ps vs l i pair w r u us args d.
    oc_sizes k /\ lh_live k e y /\ lh_agrees (lh_vocab e) y w /\
    lh_stored_sig ps vs l rho cap (lh_derives e (LENGTH us) rho cap) i pair /\
    list_of_seq rho (LENGTH us) = MAP (lh_leval r) us /\
    LENGTH args = LENGTH (lh_peer_tel ps vs l i) /\
    lh_walk_fields k y rho (\j. lh_star k) (lh_peer_tel ps vs l i)
              (MAP (lh_eval k w r u) args) d
    ==> ?t. lh_supplied k w r u (lh_inst (lh_actuals us) (lh_close (FST pair) (SND pair))) args t`;
  lh_check "LH_NAT_METHOD_CLOSURE" LH_NAT_METHOD_CLOSURE
    `!k:num->A->bool a en rc b z m.
    let R = lh_app k (lh_twice k rc (lh_const k a b) z) m in
    oc_sizes k /\ a IN lh_class k 1 /\ lh_coords (lh_el k a) en /\
    b IN lh_class k 1 /\ z IN lh_el k b /\ m IN lh_el k (lh_arrow k a (lh_arrow k b b)) /\
    lh_app k R (en 0) = z /\
    (!i. lh_app k R (en (SUC i)) = lh_twice k m (en i) (lh_app k R (en i)))
    ==> !i. lh_app k R (en i) IN lh_el k b`;
  lh_check "LH_NAT_METHOD_WALK" LH_NAT_METHOD_WALK
    `!k:num->A->bool w rho a z s b base mth n.
    let D = w (lh_global a []) [] in
    oc_sizes k /\ rho 0 = 1 /\ D IN lh_class k 1 /\
    w (lh_global z []) [] IN lh_el k D /\
    (!x. x IN lh_el k D ==> lh_app k (w (lh_global s []) []) x IN lh_el k D) /\
    b IN lh_class k 1 /\ base IN lh_el k b /\
    mth IN lh_el k (lh_arrow k D (lh_arrow k b b)) /\
    n IN lh_el k D
    ==> ?d. lh_walk_fields k w rho (\j. lh_star k)
      (lh_peer_tel [] [lh_nat_view a z s] (lh_param 0) 0)
      [lh_const k D b; base; mth; n] d`;
  lh_check "LH_NAT_ZERO_CALL" LH_NAT_ZERO_CALL
    `!k:num->A->bool w e r d a z s c rows b t.
    let R = lh_app k (lh_twice k (w (lh_global c [1]) []) (d 0) (d 1)) (d 2) in
    lh_installed_peers k w e 0 r 2 /\
    MEM (lh_group 1 (lh_param 0) [lh_nat_view a z s] [c] rows) e /\ LENGTH rows = 2 /\
    lh_supplied_prefix k w e 0 r 2 d z [] [] b /\
    lh_supplied_prefix k w e 0 r 2 d c [lh_succ lh_zero]
      [lh_var 0;lh_var 1;lh_var 2;(lh_const_tm z [])] t /\
    (w (lh_global z []) []) IN lh_el k (w (lh_global a []) [])
    ==> lh_app k R (w (lh_global z []) []) = d 1`;
  lh_check "LH_NAT_SUCCESSOR_CALL" LH_NAT_SUCCESSOR_CALL
    `!k:num->A->bool w e r d a z s c rows b t.
    let R = lh_app k (lh_twice k (w (lh_global c [1]) []) (d 0) (d 1)) (d 2) in
    lh_installed_peers k w e 0 r 2 /\
    MEM (lh_group 1 (lh_param 0) [lh_nat_view a z s] [c] rows) e /\ LENGTH rows = 2 /\
    lh_supplied_prefix k w e 0 r 2 d s [] [lh_var 3] b /\
    lh_supplied_prefix k w e 0 r 2 d c [lh_succ lh_zero]
      [lh_var 0;lh_var 1;lh_var 2;(lh_apply (lh_const_tm s []) (lh_var 3))] t /\
    (lh_app k (w (lh_global s []) []) (d 3)) IN lh_el k (w (lh_global a []) [])
    ==> lh_app k R (lh_app k (w (lh_global s []) []) (d 3)) = lh_twice k (d 2) (d 3) (lh_app k R (d 3))`;
  lh_check "LH_NAT_HEADER_AGREEMENT" LH_NAT_HEADER_AGREEMENT
    `!k:num->A->bool y w old rho a z s d xs.
    lh_agrees (lh_vocab old) y w /\
    (!i. MEM i [a;z;s] ==> lh_global i [] IN lh_vocab old) /\
    lh_walk_fields k w rho (\j. lh_star k) (lh_peer_tel [] [lh_nat_view a z s] (lh_param 0) 0) xs d
    ==> lh_walk_fields k y rho (\j. lh_star k) (lh_peer_tel [] [lh_nat_view a z s] (lh_param 0) 0) xs d`;
  lh_check "LH_NAT_SUPPLY" LH_NAT_SUPPLY
    `!k:num->A->bool w e r d a z s c b t.
    let D = w (lh_global a []) [] in
    oc_sizes k /\ lh_nat_signature k w e a z s c /\ D IN lh_class k 1 /\
    w (lh_global z []) [] IN lh_el k D /\
    (!x. x IN lh_el k D ==> lh_app k (w (lh_global s []) []) x IN lh_el k D) /\
    b IN lh_class k 1 /\ d 0 = lh_const k D b /\ d 1 IN lh_el k b /\
    d 2 IN lh_el k (lh_arrow k D (lh_arrow k b b)) /\ lh_eval k w r d t IN lh_el k D
    ==> ?u. lh_supplied_prefix k w e 0 r 2 d c [lh_succ lh_zero]
         [lh_var 0;lh_var 1;lh_var 2;t] u`;
  lh_check "LH_COORD_SUCCESSORS" LH_COORD_SUCCESSORS
    `!d:A->bool en z f.
    lh_coords d en /\ z = en 0 /\ (!i. f (en i) = en (SUC i))
    ==> z IN d /\ (!x. x IN d ==> f x IN d) /\ (!i. en i IN d)`;
  lh_check "LH_CONSTANT_ROWS" LH_CONSTANT_ROWS
    `!k:num->A->bool w e r d a z s c b.
    let D = w (lh_global a []) [] and Z = w (lh_global z []) [] and S = w (lh_global s []) [] in
    let R = lh_app k (lh_twice k (w (lh_global c [1]) []) (d 0) (d 1)) (d 2) in
    oc_sizes k /\ lh_installed_peers k w e 0 r 2 /\ lh_nat_signature k w e a z s c /\
    lh_decl e 0 r 2 z [] (lh_const_tm a []) /\
    lh_decl e 0 r 2 s [] (lh_pi_tm (lh_const_tm a []) (lh_const_tm a [])) /\
    D IN lh_class k 1 /\ Z IN lh_el k D /\
    (!x. x IN lh_el k D ==> lh_app k S x IN lh_el k D) /\
    b IN lh_class k 1 /\ d 0 = lh_const k D b /\ d 1 IN lh_el k b /\
    d 2 IN lh_el k (lh_arrow k D (lh_arrow k b b)) /\ d 3 IN lh_el k D
    ==> lh_app k R Z = d 1 /\
        lh_app k R (lh_app k S (d 3)) = lh_twice k (d 2) (d 3) (lh_app k R (d 3))`;
  lh_check "LH_NAT_SIGNATURE_ROWS" LH_NAT_SIGNATURE_ROWS
    `!k:num->A->bool w e r a z s c en.
    let D = w (lh_global a []) [] in
    oc_sizes k /\ lh_installed_peers k w e 0 r 2 /\ lh_nat_signature k w e a z s c /\
    lh_decl e 0 r 2 z [] (lh_const_tm a []) /\
    lh_decl e 0 r 2 s [] (lh_pi_tm (lh_const_tm a []) (lh_const_tm a [])) /\
    D IN lh_class k 1 /\ lh_coords (lh_el k D) en /\
    w (lh_global z []) [] = en 0 /\
    (!i. lh_app k (w (lh_global s []) []) (en i) = en (SUC i))
    ==> lh_num_rows k D en ((w:lh_symbol->A list->A) (lh_global c [1]) []) /\
        lh_num_rec k D en ((w:lh_symbol->A list->A) (lh_global c [1]) [])`;
  lh_check "LH_BLOCK_AT_RANK" LH_BLOCK_AT_RANK
    `!l cap n fs nr c.
    lh_program lh_catalog cap [] l /\ MEM (lh_block n fs nr) (lh_record_run [] l) /\
    MEM c (MAP lh_name fs)
    ==> ?ks hits wide vs packs.
      FST (EL (lh_record_rank l c - 1) l) = lh_inductives n fs ks hits wide vs packs`;
  lh_check "LH_GROUP_SIZE_TX" LH_GROUP_SIZE_TX
    `!tx e s cap items n v vs peers rows.
    lh_transaction lh_catalog e s cap tx (APPEND e items) /\
    MEM (lh_group n v vs peers rows) items ==>
    LENGTH rows = LENGTH (lh_rows vs)`;
  lh_check "LH_RECORD_GROUP_SIZE" LH_RECORD_GROUP_SIZE
    `!bound e a n v vs peers rows.
    lh_step_check lh_catalog bound e a /\ MEM (lh_group n v vs peers rows) (lh_contribution a)
    ==> LENGTH rows = LENGTH (lh_rows vs)`;
  lh_check "LH_NAT_ROLE_TX" LH_NAT_ROLE_TX
    `!tx e r cap items c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof lh_r_nat c) items ==> ?cs. tx = lh_designation lh_nat_roles cs`;
  lh_check "LH_NAT_REGISTRATION" LH_NAT_REGISTRATION
    `!l limit. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_present e lh_nat_roles
    ==> ?nr. MEM (lh_block 0 [lh_nat_family (lh_id_of e lh_r_nat)
          (lh_id_of e lh_r_z) (lh_id_of e lh_r_s)] nr) e`;
  lh_check "LH_HEADER_PATH" LH_HEADER_PATH
    `!e m r cap fs c y t.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared e /\ lh_indexed e /\ lh_fresh e (lh_names fs) /\ MEM c (MAP lh_name fs) /\
    lh_path (lh_derives exp m r cap) [] (lh_const_tm c []) y t
    ==> y = lh_const_tm c []`;
  lh_check "LH_SUCCESSOR_EXPOSE" LH_SUCCESSOR_EXPOSE
    `!e r cap c z s h bs sh.
    let fs = [lh_nat_family c z s] in
    let exp = APPEND e (lh_permit r (lh_headers 0 fs)) in
    lh_prepared e /\ lh_indexed e /\ lh_fresh e (lh_names fs) /\
    lh_expose exp 0 r cap (lh_derives exp 0 r cap) (lh_derives e 0 r cap) fs [] h [] [] I
      (lh_const_tm c []) bs sh
    ==> sh = lh_child 0 [] []`;
  lh_check "LH_SUCCESSOR_SHAPES" LH_SUCCESSOR_SHAPES
    `!e r cap c z s h v.
    let fs = [lh_nat_family c z s] in
    let exp = APPEND e (lh_permit r (lh_headers 0 fs)) in
    lh_prepared e /\ lh_indexed e /\ lh_fresh e (lh_names fs) /\
    lh_positive e exp 0 r cap fs [] h [v]
    ==> lh_shapes v = [[];[lh_child 0 [] []]]`;
  lh_check "LH_NAT_EXPANDS" LH_NAT_EXPANDS
    `!e c z s p q g.
    lh_expand_fam e [c] p q I (lh_nat_family c z s) g ==> g = lh_nat_family c z s`;
  lh_check "LH_SINGLE_VIEW_OWNER" LH_SINGLE_VIEW_OWNER
    `!e m r cap fs ks hits wide v packs out.
    lh_install e m r cap fs ks hits wide [v] packs out
    ==> MEM (lh_owner v) fs /\
        ?ss. v = lh_component (lh_owner v) (lh_formals m)
          (lh_vars (LENGTH (lh_pars (HD fs))) 0) (lh_owner v) ss`;
  lh_check "LH_NAT_WIDE" LH_NAT_WIDE
    `!e r cap a z s ks hits wide v packs out.
    lh_install e 0 r cap [lh_nat_family a z s] ks hits wide [v] packs out
    ==> wide = [lh_nat_family a z s]`;
  lh_check "LH_NAT_RECORD" LH_NAT_RECORD
    `!xs t ys cap m fs ks hits wide v packs a z s nr.
    let e = lh_record_run [] xs in
    lh_program lh_catalog cap [] (APPEND xs (CONS t ys)) /\
    FST t = lh_inductives m fs ks hits wide [v] packs /\
    lh_name (lh_owner v) = a /\
    MEM (lh_block 0 [lh_nat_family a z s] nr) (lh_record_run [] (APPEND xs (CONS t ys)))
    ==> m = 0 /\ fs = [lh_nat_family a z s] /\ v = lh_nat_view a z s`;
  lh_check "LH_SINGLE_PEER_KEY" LH_SINGLE_PEER_KEY
    `!limit e t m fs ks hits wide v packs n l c tys rows ns out.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_inductives m fs ks hits wide [v] packs /\
    MEM (lh_peers n l [c] tys rows) packs /\ lh_same_keys (lh_record_out e t) out /\
    MEM (lh_checked c ns) out /\ LENGTH ns = n
    ==> MEM (lh_sig c n (lh_close (FST (EL 0 tys)) (SND (EL 0 tys)))) out /\
        ?s. lh_backs e t s /\ list_of_seq s n = ns`;
  lh_check "LH_RETAIN_PEER_SKELETON" LH_RETAIN_PEER_SKELETON
    `!k:num->A->bool raw next limit xs t ys m fs ks hits wide vs packs s n l peers tys rows.
    let handler = lh_block_handler k next and e = lh_record_run [] xs in
    let w = lh_prefix_table k raw handler xs in
    let after = APPEND xs [t] and all = APPEND xs (CONS t ys) in
    let pub = lh_prefix_table k raw handler after in
    let rho = lh_select_levels e t (list_of_seq s n) in
    let old = APPEND e (lh_permit rho (lh_skeleton m fs vs)) in
    lh_realized_prefix k raw handler limit all /\
    lh_step_check lh_catalog limit e t /\ lh_backs e t s /\
    FST t = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_peers n l peers tys rows) packs /\ lh_agrees (lh_vocab e) w (next e w t)
    ==> lh_live k old pub /\
        lh_agrees (lh_vocab old) pub (lh_prefix_table k raw handler all) /\
        list_of_seq rho n = list_of_seq s n /\
        lh_pack_ok old (APPEND e (lh_permit rho (lh_headers m wide))) m rho (lh_select_cap e t)
          (lh_pars (HD fs)) (lh_height (HD fs)) wide vs (lh_peers n l peers tys rows)`;
  lh_check "LH_NAT_VOCAB" LH_NAT_VOCAB
    `!e rho a z s i. MEM i [a;z;s]
    ==> lh_global i [] IN lh_vocab
      (APPEND e (lh_permit rho (lh_skeleton 0 [lh_nat_family a z s] [lh_nat_view a z s])))`;
  lh_check "LH_NAT_SIGNATURE_AT" LH_NAT_SIGNATURE_AT
    `!k:num->A->bool raw next limit xs t ys ks hits wide packs tys rs rows c a z s.
    let handler = lh_block_handler k next and e = lh_record_run [] xs in
    let history = APPEND xs (CONS t ys) in
    let out = lh_record_run [] history and final = lh_prefix_table k raw handler history in
    lh_realized_prefix k raw handler limit history /\
    (!old w t. lh_inductive_record t ==> next old w t = w) /\
    lh_program lh_catalog limit [] history /\
    FST t = lh_inductives 0 [lh_nat_family a z s] ks hits wide [lh_nat_view a z s] packs /\
    MEM (lh_peers 1 (lh_param 0) [c] tys rs) packs /\
    MEM (lh_group 1 (lh_param 0) [lh_nat_view a z s] [c] rows) (lh_contribution t) /\
    MEM (lh_group 1 (lh_param 0) [lh_nat_view a z s] [c] rows) out /\ MEM (lh_checked c [1]) out
    ==> lh_nat_signature k final out a z s c`;
  lh_check "LH_HISTORY_NAT_SIGNATURE" LH_HISTORY_NAT_SIGNATURE
    `!k:num->A->bool raw next limit l c.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l /\
    (!old w t. lh_inductive_record t ==> next old w t = w) /\
    lh_present e lh_nat_roles /\ lh_nat_peer e c
    ==> lh_nat_signature k w e (lh_id_of e lh_r_nat) (lh_id_of e lh_r_z) (lh_id_of e lh_r_s) c`;
  lh_check "LH_BLOCK_GRANT_SIGNATURE" LH_BLOCK_GRANT_SIGNATURE
    `!l limit m fs nr f c ns.
    let out = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM (lh_block m fs nr) out /\ MEM f fs /\
    MEM c (lh_ctors f) /\ MEM (lh_checked (lh_name f) ns) out /\ LENGTH ns = m
    ==> MEM (lh_sig (lh_cname c) m (lh_con_type m f c)) out /\
        MEM (lh_checked (lh_cname c) ns) out`;
  lh_check "LH_NAT_DECLARATIONS" LH_NAT_DECLARATIONS
    `!l limit a z s nr r.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM (lh_block 0 [lh_nat_family a z s] nr) e
    ==> lh_decl e 0 r 2 z [] (lh_const_tm a []) /\
        lh_decl e 0 r 2 s [] (lh_pi_tm (lh_const_tm a []) (lh_const_tm a []))`;
  lh_check "LH_HISTORY_NUM_REC" LH_HISTORY_NUM_REC
    `!k:num->A->bool raw next limit l en c.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l /\
    (!old w t. lh_inductive_record t ==> next old w t = w) /\
    lh_present e lh_nat_roles /\ lh_numbers k w e en /\ lh_nat_peer e c
    ==> lh_num_rows k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
        lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) [])`;
  lh_check "LH_HISTORY_CATALOG_COMPATIBLE" LH_HISTORY_CATALOG_COMPATIBLE
    `!k:num->A->bool raw next limit l en bt op name t.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l /\
    (!old w t. lh_inductive_record t ==> next old w t = w) /\
    lh_operations k w e en bt /\ lh_catalog e op name t
    ==> !r d. lh_eval k w r d t = lh_operation_value k w e en bt op /\
              (!m n. lh_twice k (lh_eval k w r d t) (en m) (en n) = lh_result en bt op m n)`;;
