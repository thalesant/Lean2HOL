(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_OBSERVED_COPIES; LH_TRACE_TARGET; LH_INSTALLED_TARGET;
     LH_ROW_TWINS; LH_ROW_ORIGINS; LH_PERSISTENT_RETURN;
     LH_EXPANDED_ORIGINS; LH_ORIGIN_ACCESS; LH_ORIGIN_BLOCK;
     LH_HISTORY_REPLAY_ORIGINS] in
  if List.length results <> 10 || List.length (List.sort_uniq compare results) <> 10
  then failwith "stage 14 replay_origins inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 replay_origins result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_TRACE_TARGET" LH_TRACE_TARGET
    `!zs e m r cap p q fs ps h g c u own js ss slots rs.
    lh_field_trace e m r cap p q fs ps h g c u own js zs ss slots rs
    ==> !k:num->A->bool d shape n z i ds ts.
         lh_branch_at k d slots shape n z i ds ts ==> i < LENGTH fs`;
  lh_check "LH_INSTALLED_TARGET" LH_INSTALLED_TARGET
    `!e m r cap fs ks hits wide vs packs out z.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    lh_install e m r cap fs ks hits wide vs packs out /\ z IN lh_row_range vs
    ==> !k:num->A->bool d shape n u i ds ts.
         lh_branch_at k d (FST (lh_at_row vs pick z)) shape n u i ds ts
         ==> i < LENGTH wide`;
  lh_check "LH_ROW_TWINS" LH_ROW_TWINS
    `!l0 limit0 l limit e0 us r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 q0 roots0 bundles0
     e m r cap fs ks hits wide vs packs out q roots bundles qs i z b z' j.
    let ps = lh_pars (HD fs) and ps0 = lh_pars (HD fs0) in
    let p = (lh_formals m,LENGTH ps) and p0 = (lh_formals (LENGTH us),LENGTH ps0) in
    let s = MAP lh_name fs and s0 = MAP lh_name fs0 in
    let a = lh_row_ctor vs z' and a0 = lh_row_ctor vs0 z in
    let c = EL (lh_row_tag vs z') (lh_ctors (EL (lh_row_index vs z') wide)) in
    let c0 = EL (lh_row_tag vs0 z) (lh_ctors (EL (lh_row_index vs0 z) wide0)) in
    let sigs0 = APPEND e0 (lh_permit r0 (lh_headers (LENGTH us) fs0)) in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_program lh_catalog limit0 [] l0 /\ e0 = lh_record_run [] l0 /\ lh_prepared sigs0 /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\ lh_prepared sigs /\
    lh_install e0 (LENGTH us) r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 /\
    lh_renaming e0 (LENGTH us) fs0 ps0 ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_row_at vs0 i z j /\ lh_row_at vs b z' j /\ a = lh_special_ctor ps us qs a0
    ==> lh_twin_fields e0 s0 p0 q0 hits0 (LENGTH us) (lh_vocab sigs0) r0
          e s p q hits (lh_feed lh_var qs) (lh_actuals us)
          (lh_fields c0) (lh_fields c)`;
  lh_check "LH_ROW_ORIGINS" LH_ROW_ORIGINS
    `!k:num->A->bool v0 x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       nr names zs fields y coords rows owner result witness
       a m1 cap1 fs1 ks1 hits1 wide1 vs1 packs1 out1 q1 roots1 bundles1 args z p shape.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and ps1 = lh_pars (HD fs1) and h1 = lh_height (HD fs1) in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let exp1 = APPEND now (lh_permit r (lh_headers m1 wide1)) in
    let v = lh_comparison_table k a now m1 r cap1 fs1 wide1 ps1 h1 vs1 ks1 q1 in
    let pick = lh_pick_row now exp1 m1 r cap1 wide1 ps1 h1 vs1 in
    let slots = FST (lh_at_row vs1 pick z) and ev = lh_eval k a r in
    let ds = lh_fields (EL (lh_row_tag vs1 z) (lh_ctors (EL (lh_row_index vs1 z) wide1))) in
    let exp = APPEND e (lh_permit r0 (lh_headers m wide)) in
    let old = lh_truth_rules k (lh_eval k y r0) x coords rows owner result in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\ lh_indexed e /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < LENGTH ps /\
    oc_sizes k /\ lh_live k now a /\ lh_indexed now /\
    lh_install now m1 r cap1 fs1 ks1 hits1 wide1 vs1 packs1 out1 /\
    lh_renaming now m1 fs1 ps1 ks1 hits1 wide1 q1 roots1 bundles1 /\
    lh_walk_fields k a r (\j. lh_star k) ps1 args d /\ z IN lh_row_range vs1 /\
    lh_written_at k v r d wide1 vs1 p z fields /\ lh_match_given k slots shape fields /\
    shape IN lh_choices k ev d slots /\
    lh_twin_fields e (MAP lh_name fs) (lh_formals m,LENGTH ps) q hits m (lh_vocab sigs) r0
        now (MAP lh_name fs1) (lh_formals m1,LENGTH ps1) q1 hits1 s rho zs ds /\
    (!w. lh_agrees (lh_vocab exp) v0 w
         ==> lh_return_row k w e m r0 cap wide ps x zs fields y coords rows owner result witness) /\
    lh_observed_copies k v0 v x r d s rho e m r0 cap fs hits wide vs q
        now m1 cap1 fs1 hits1 wide1 vs1 q1 names
    ==> !n u b es ts sample.
        lh_branch_at k d slots shape n u b es ts /\ ~(b < LENGTH fs1) /\
        sample IN lh_samples k ev u es
        ==> lh_child_origin names s (\i. lh_inst rho (lh_catalogue_call vs i))
              (lh_prior_inputs old witness) (lh_catalogue_prefix now wide1 vs1 b)
              (MAP (ev (lh_extend_tuple k u sample)) ts)`;
  lh_check "LH_PERSISTENT_RETURN" LH_PERSISTENT_RETURN
    `!k:num->A->bool e m r cap fs ks hits wide vs packs out u x fields y
       xs witness l p.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let z = lh_row_number k witness in
    let c = EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let cs = lh_row_range vs and owner = lh_row_index vs and ev = lh_eval k y r in
    let prev = lh_truth_rules k ev x cs rows owner result in
    let C = lh_written_at k u r x wide vs in
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_prepared e /\ lh_agrees (lh_vocab e) y u /\
    lh_prepared exp /\
    lh_walk_fields k y r (\j. lh_star k) ps xs x /\
    lh_applicable prev witness /\ z IN cs /\ C p z fields /\
    lh_match_given k (rows z) (SND (lh_unpair k witness)) fields /\
    lh_field_tuple k (rows z) fields = SND (lh_unpair k witness) /\
    0 < l /\ (!j. j IN cs ==> lh_layout k ev l x (rows j)) /\
    lh_predicate_presentation k ev x cs rows owner result (lh_generated prev) C
    ==> !w. lh_agrees (lh_vocab exp) u w
         ==> lh_return_row k w e m r cap wide ps x (lh_fields c) fields y cs rows owner result witness`;
  lh_check "LH_EXPANDED_ORIGINS" LH_EXPANDED_ORIGINS
    `!k:num->A->bool v0 x r d qs us xs ys limit limit0 e r0 cap fs ks hits wide vs packs out q roots bundles
       nr names y past l a m1 cap1 fs1 ks1 hits1 wide1 vs1 packs1 out1 q1 roots1 bundles1 args X P l1.
    let now = lh_record_run [] (APPEND xs ys) and m = LENGTH us in
    let s = lh_feed lh_var qs and rho = lh_actuals us in
    let ps = lh_pars (HD fs) and ps1 = lh_pars (HD fs1) in
    let h = lh_height (HD fs) and h1 = lh_height (HD fs1) in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let sigs1 = APPEND now (lh_permit r (lh_headers m1 fs1)) in
    let exp = APPEND e (lh_permit r0 (lh_headers m wide)) in
    let exp1 = APPEND now (lh_permit r (lh_headers m1 wide1)) in
    let v = lh_comparison_table k a now m1 r cap1 fs1 wide1 ps1 h1 vs1 ks1 q1 in
    let pick = lh_pick_row e exp m r0 cap wide ps h vs in
    let pick1 = lh_pick_row now exp1 m1 r cap1 wide1 ps1 h1 vs1 in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let rows1 = FST o lh_at_row vs1 pick1 and result1 = SND o lh_at_row vs1 pick1 in
    let ev = lh_eval k y r0 and ev1 = lh_eval k a r in
    let cs = lh_row_range vs and cs1 = lh_row_range vs1 in
    let owner = lh_row_index vs and owner1 = lh_row_index vs1 in
    let old = lh_truth_rules k ev x cs rows owner result in
    let sys = lh_truth_rules k ev1 d cs1 rows1 owner1 result1 in
    let C = lh_written_at k v0 r0 x wide vs and C1 = lh_written_at k v r d wide1 vs1 in
    let prefix = lh_catalogue_prefix now wide1 vs1 and copy = \i. ~(i < LENGTH fs1) in
    let W = \i. lh_inst rho (lh_catalogue_call vs i) in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_program lh_catalog limit0 [] xs /\ lh_prepared e /\ lh_prepared sigs /\
    MEM (lh_block m fs nr) now /\ lh_indexed e /\ lh_prepared sigs1 /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < LENGTH ps /\
    lh_prepared exp /\ lh_agrees (lh_vocab e) y v0 /\
    lh_walk_fields k y r0 (\j. lh_star k) ps past x /\
    oc_sizes k /\ lh_live k now a /\ lh_indexed now /\
    lh_install now m1 r cap1 fs1 ks1 hits1 wide1 vs1 packs1 out1 /\
    lh_renaming now m1 fs1 ps1 ks1 hits1 wide1 q1 roots1 bundles1 /\
    lh_walk_fields k a r (\j. lh_star k) ps1 args d /\
    0 < l /\ (!j. j IN cs ==> lh_layout k ev l x (rows j)) /\
    lh_predicate_presentation k ev x cs rows owner result (lh_generated old) C /\
    0 < l1 /\ (!j. j IN cs1 ==> lh_layout k ev1 l1 d (rows1 j)) /\
    lh_predicate_presentation k ev1 d cs1 rows1 owner1 result1 (lh_mix copy X P) C1 /\
    (!p z fields b.
       z IN cs /\ C p z fields /\ copy b /\ prefix b = lh_sub s (W (FST p))
       ==> b < LENGTH wide1 /\ lh_row_at vs (FST p) z (lh_row_tag vs z) /\
           ?z'. z' IN cs1 /\ lh_row_at vs1 b z' (lh_row_tag vs z) /\
             lh_row_ctor vs1 z' = lh_special_ctor ps1 us qs (lh_row_ctor vs z) /\
             C1 (b,SND p) z' fields) /\
    lh_observed_copies k v0 v x r d s rho e m r0 cap fs hits wide vs q
        now m1 cap1 fs1 hits1 wide1 vs1 q1 names
    ==> lh_replay_origins sys copy X P prefix names s W old`;
  lh_check "LH_ORIGIN_ACCESS" LH_ORIGIN_ACCESS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d
    ==> lh_prepared e /\ lh_prepared (APPEND e (lh_permit r (lh_headers m fs))) /\
        lh_prepared (APPEND e (lh_permit r (lh_headers m wide))) /\
        lh_agrees (lh_vocab e) w u`;
  lh_check "LH_ORIGIN_BLOCK" LH_ORIGIN_BLOCK
    `!e m r cap fs ks hits wide vs packs out q roots bundles gs us qs
       k:num->A->bool y r0 v d x.
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    MEM (lh_nested gs us qs) ks /\
    lh_walk_fields k y r0 (\j. lh_star k) (lh_pars (HD gs)) (MAP (lh_eval k v r d) qs) x
    ==> 0 < LENGTH (lh_pars (HD gs)) /\ ?nr. MEM (lh_block (LENGTH us) gs nr) e`;
  lh_check "LH_HISTORY_REPLAY_ORIGINS" LH_HISTORY_REPLAY_ORIGINS
    `!k:num->A->bool raw next limit xs a ys m r cap fs ks hits wide vs packs out q roots bundles zs d
       gs us qs ks0 hits0 wide0 vs0 packs0 q0 roots0 bundles0 x names.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let r0 = lh_select_levels old a (MAP (lh_leval r) us) and n = LENGTH us in
    let c = lh_select_cap old a and pars = lh_pars (HD gs) in
    let u0 = lh_comparison_table k y old n r0 c gs wide0 pars (lh_height (HD gs)) vs0 ks0 q0 in
    let exp0 = APPEND old (lh_permit r0 (lh_headers n wide0)) and ev0 = lh_eval k y r0 in
    let pick0 = lh_pick_row old exp0 n r0 c wide0 pars (lh_height (HD gs)) vs0 in
    let rows0 = FST o lh_at_row vs0 pick0 and result0 = SND o lh_at_row vs0 pick0 in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) and ev = lh_eval k w r in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let cs0 = lh_row_range vs0 and cs = lh_row_range vs in
    let prev = lh_truth_rules k ev0 x cs0 rows0 (lh_row_index vs0) result0 in
    let sys = lh_truth_rules k ev d cs rows (lh_row_index vs) result in
    let C0 = lh_written_at k u0 r0 x wide0 vs0 and C = lh_written_at k u r d wide vs in
    let copy = \i. ~(i < LENGTH fs) and pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | lh_index_domain k w r d wide z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    let s = lh_feed lh_var qs and rho = lh_actuals us in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\ lh_ctor_data k y old /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ MEM (lh_nested gs us qs) ks /\
    FST a = lh_inductives n gs ks0 hits0 wide0 vs0 packs0 /\
    list_of_seq r0 n = MAP (lh_leval r) us /\
    lh_install old n r0 c gs ks0 hits0 wide0 vs0 packs0 (APPEND old (FST (SND a))) /\
    lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_walk_fields k y r0 (\t. lh_star k) pars (MAP (lh_eval k v r d) qs) x /\
    (!i. i < LENGTH qs ==> lh_eval k v r d (lh_feed lh_var qs i) = x i) /\
    lh_leval r h = 0 /\ (!j. j IN cs0 ==> lh_layout k ev0 (SUC c) x (rows0 j)) /\
    lh_predicate_presentation k ev0 x cs0 rows0 (lh_row_index vs0) result0 (lh_generated prev) C0 /\
    (!c. lh_named old c ==> ~MEM c names) /\
    lh_observed_copies k u0 u x r d s rho old n r0 c gs hits0 wide0 vs0 q0
        e m cap fs hits wide vs q names
    ==> lh_replay_origins sys copy X P (lh_catalogue_prefix e wide vs) names s
          (\i. lh_inst rho (lh_catalogue_call vs0 i)) prev`;;
