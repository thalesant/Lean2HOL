(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_KEPT_STACK; LH_FIXED_STACK; LH_VIEW_STACK;
     LH_SUPPLY_LAYOUT; LH_SUPPLIED_BASE; LH_PACK_REALIZE;
     LH_SUPPLIED_RULE; LH_PACK_SUPPLIED] in
  if List.length results <> 8 || List.length (List.sort_uniq compare results) <> 8
  then failwith "stage 14 supplied_rule inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 supplied_rule result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_KEPT_STACK" LH_KEPT_STACK
    `!k:num->A->bool y public f j n r cap us t rho x d.
    let c = EL j (lh_ctors f) in
    ~MEM lh_templates public /\ lh_keeps_ctor k y public f j /\
    lh_decl public n r cap (lh_cname c) us t /\
    list_of_seq rho (LENGTH us) = MAP (lh_leval r) us /\
    (!i. i < LENGTH (lh_pars f) ==> x i = d i)
    ==> lh_binders (lh_fields c) /\
        lh_ctor_meaning k y rho x c = lh_ctor_meaning k y rho d c`;
  lh_check "LH_FIXED_STACK" LH_FIXED_STACK
    `!k:num->A->bool y rho x d ps args.
    ALL (lh_scope (LENGTH (ps:lh_entry list))) args /\
    (!i. i < LENGTH ps ==> x i = d i)
    ==> MAP (lh_eval k y rho x) args = MAP (lh_eval k y rho d) args`;
  lh_check "LH_VIEW_STACK" LH_VIEW_STACK
    `!k:num->A->bool y public n r cap vs' t a m pars j rho x d.
    let f = lh_owner a in
    let c = EL j (lh_ctors (lh_spec a)) in
    ~MEM lh_templates public /\ lh_keeps_ctor k y public f j /\
    lh_decl public n r cap (lh_cname c) vs' t /\
    (lh_original_view m pars f a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) f) /\
    j < LENGTH (lh_ctors f) /\ LENGTH (lh_fixed_args a) = LENGTH (lh_pars f) /\
    ALL (lh_scope (LENGTH pars)) (lh_fixed_args a) /\
    LENGTH vs' = LENGTH (lh_levels a) /\ MAP (lh_leval r) vs' = MAP (lh_leval rho) (lh_levels a) /\
    (!i. i < LENGTH pars ==> x i = d i)
    ==> MAP (lh_eval k y rho x) (lh_fixed_args a) = MAP (lh_eval k y rho d) (lh_fixed_args a) /\
        lh_ctor_meaning k y rho x c = lh_ctor_meaning k y rho d c`;
  lh_check "LH_SUPPLY_LAYOUT" LH_SUPPLY_LAYOUT
    `!e m b cap fs ps h ks hits wide vs a public.
    lh_check_families e m b cap fs ps h /\
    lh_expansion e m b cap fs ps h ks hits wide vs /\
    MEM a vs /\ lh_includes e public /\ MEM (lh_block m fs (lh_nonrec fs vs)) public
    ==> lh_listed public (lh_owner a) /\ lh_q1 b h (lh_spec a) /\
        (lh_original_view m ps (lh_owner a) a \/
         lh_spec a = lh_special ps (lh_levels a) (lh_fixed_args a) (lh_owner a)) /\
        LENGTH (lh_fixed_args a) = LENGTH (lh_pars (lh_owner a)) /\
        ALL (lh_scope (LENGTH ps)) (lh_fixed_args a)`;
  lh_check "LH_SUPPLIED_BASE" LH_SUPPLIED_BASE
    `!k:num->A->bool y public n r cap u us ps xs vs' qs t a m pars j js start.
    let ev = lh_eval k y r u and rho = lh_leval r o lh_actuals us in
    let d = lh_row_values start (MAP ev ps) and f = lh_owner a in
    let c = EL j (lh_ctors (lh_spec a)) in
    ~MEM lh_templates public /\ lh_keeps_ctor k y public f j /\
    (lh_original_view m pars f a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) f) /\
    j < LENGTH (lh_ctors f) /\ LENGTH ps = LENGTH pars /\
    LENGTH (lh_fixed_args a) = LENGTH (lh_pars f) /\
    ALL (lh_scope (LENGTH pars)) (lh_fixed_args a) /\
    ALL2 lh_lequiv vs' (MAP (lh_lsub (lh_actuals us)) (lh_levels a)) /\
    MAP ev qs = MAP ev (MAP (lh_open_many ps o lh_inst (lh_actuals us)) (lh_fixed_args a)) /\
    LENGTH xs = LENGTH (lh_fields c) /\
    lh_supplied_prefix k y public n r cap u (lh_cname c) vs' (APPEND qs xs) t /\
    MAP ev js = MAP ev (MAP (lh_open_many (APPEND ps xs) o lh_inst (lh_actuals us)) (lh_results c))
    ==> MAP (lh_leval r) vs' = MAP (lh_leval rho) (lh_levels a) /\
        MAP ev qs = MAP (lh_eval k y rho d) (lh_fixed_args a) /\
        SND (lh_ctor_meaning k y rho d c) (MAP ev js) (MAP ev xs)`;
  lh_check "LH_PACK_REALIZE" LH_PACK_REALIZE
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho l limit.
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
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    lh_root_operations k w v y m r fs ps h
    ==> !j. j IN lh_row_range vs ==>
        let i = lh_row_index vs j and a = EL (lh_row_index vs j) vs in
        let op = lh_eval k y rho d
            (lh_call (lh_cname (lh_row_ctor vs j)) (lh_levels a) (lh_fixed_args a)) in
        i < LENGTH vs /\ lh_row_tag vs j < LENGTH (lh_ctors (lh_owner a)) /\
        !ix ys. SND (lh_ctor_meaning k y rho d (lh_row_ctor vs j)) ix ys ==>
          lh_public_code k y rho d vs (i,ix) IN lh_class k (lh_leval r h) /\
          ?s f. lh_applicable sys (s,f) /\ lh_row_number k s = j /\
                lh_out sys (s,f) = ((i,ix),lh_run_args k op ys) /\
                lh_stored k ev d rows s f F = ys`;
  lh_check "LH_SUPPLIED_RULE" LH_SUPPLIED_RULE
    `!k:num->A->bool y public n r cap u us ps xs vs' qs t m pars j js i tag vs b h
      v rows sys:(num#A list,A,A,A#(A->A))lh_system.
    let ev = lh_eval k y r u and rho = lh_leval r o lh_actuals us in
    let d = lh_row_values (\z. lh_star k) (MAP ev ps) and a = EL i vs in
    let c = lh_row_ctor vs j and f = lh_owner a in
    let op = lh_eval k y rho d (lh_call (lh_cname c) (lh_levels a) (lh_fixed_args a)) in
    ~MEM lh_templates public /\ lh_ctor_data k y public /\ lh_row_at vs i j tag /\
    lh_listed public f /\ lh_q1 b h (lh_spec a) /\
    (lh_original_view m pars f a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) f) /\
    tag < LENGTH (lh_ctors f) /\ LENGTH ps = LENGTH pars /\
    LENGTH (lh_fixed_args a) = LENGTH (lh_pars f) /\
    ALL (lh_scope (LENGTH pars)) (lh_fixed_args a) /\
    ALL2 lh_lequiv vs' (MAP (lh_lsub (lh_actuals us)) (lh_levels a)) /\
    MAP ev qs = MAP ev (MAP (lh_open_many ps o lh_inst (lh_actuals us)) (lh_fixed_args a)) /\
    LENGTH xs = LENGTH (lh_fields c) /\
    lh_supplied_prefix k y public n r cap u (lh_cname c) vs' (APPEND qs xs) t /\
    MAP ev js = MAP ev (MAP (lh_open_many (APPEND ps xs) o lh_inst (lh_actuals us)) (lh_results c)) /\
    (!ix ys. SND (lh_ctor_meaning k y rho d c) ix ys ==>
       lh_public_code k y rho d vs (i,ix) IN lh_class k (lh_leval b h) /\
       ?s g. lh_applicable sys (s,g) /\ lh_row_number k s = j /\
             lh_out sys (s,g) = ((i,ix),lh_run_args k op ys) /\
             lh_stored k v d rows s g F = ys)
    ==> (lh_k_guard vs a c ==> ev (lh_call (lh_name f) vs' (APPEND qs js)) IN lh_class k 0) /\
        ?s g. lh_applicable sys (s,g) /\ lh_row_number k s = j /\
              lh_out sys (s,g) = ((i,MAP ev js),ev (lh_call (lh_cname c) vs' (APPEND qs xs))) /\
              lh_stored k v d rows s g F = MAP ev xs`;
  lh_check "LH_PACK_SUPPLIED" LH_PACK_SUPPLIED
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles y l limit env n g bound z us args.
    let E = lh_eval k y g z and rho = lh_leval g o lh_actuals us in
    let xs = MAP E args in
    let d = lh_row_values (\j. lh_star k) xs in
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
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    lh_root_operations k w v y m r fs ps h
    /\ ~MEM lh_templates env /\ lh_ctor_data k y env /\
    lh_includes e env /\ MEM (lh_block m fs (lh_nonrec fs vs)) env
    ==> !i j tag vs' qs ys js t.
        let a = EL i vs and con = lh_row_ctor vs j in
        lh_row_at vs i j tag /\
        ALL2 lh_lequiv vs' (MAP (lh_lsub (lh_actuals us)) (lh_levels a)) /\
        MAP E qs = MAP E (MAP (lh_open_many args o lh_inst (lh_actuals us)) (lh_fixed_args a)) /\
        LENGTH ys = LENGTH (lh_fields con) /\
        lh_supplied_prefix k y env n g bound z (lh_cname con) vs' (APPEND qs ys) t /\
        MAP E js = MAP E (MAP (lh_open_many (APPEND args ys) o lh_inst (lh_actuals us)) (lh_results con))
        ==> (lh_k_guard vs a con ==>
              E (lh_call (lh_name (lh_owner a)) vs' (APPEND qs js)) IN lh_class k 0) /\
            ?s f. lh_applicable sys (s,f) /\ lh_row_number k s = j /\
                  lh_out sys (s,f) = ((i,MAP E js),E (lh_call (lh_cname con) vs' (APPEND qs ys))) /\
                  lh_stored k ev d rows s f F = MAP E ys`;;
