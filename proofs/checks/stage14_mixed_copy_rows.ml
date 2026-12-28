(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_ROW_READING; LH_READ_ROWS; LH_PAIR_LAYOUT;
     LH_PAIR_INSTALLATIONS; LH_READ_CURRENT; LH_READ_PAST;
     LH_WRITTEN_PREFIX; LH_CURRENT_COPY_CONTEXT; LH_HISTORY_WRITTEN;
     LH_MIXED_PAIR; LH_MIXED_COPY_ROWS] in
  if List.length results <> 11 || List.length (List.sort_uniq compare results) <> 11
  then failwith "stage 14 mixed_copy_rows inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 mixed_copy_rows result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_READ_ROWS" LH_READ_ROWS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y l limit rho.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\ list_of_seq rho m = list_of_seq r m
    ==> lh_row_reading k y rho d vs (lh_written_at k u r d wide vs)`;
  lh_check "LH_PAIR_LAYOUT" LH_PAIR_LAYOUT
    `!old (us:lh_level list) r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 e i.
    let a = EL i vs0 and ps = lh_pars (HD fs0) in
    lh_install old (LENGTH us) r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 /\
    lh_includes out0 e /\ i < LENGTH vs0
    ==> lh_listed e (lh_owner a) /\
        (lh_original_view (LENGTH us) ps (lh_owner a) a \/
         lh_spec a = lh_special ps (lh_levels a) (lh_fixed_args a) (lh_owner a)) /\
        LENGTH (lh_fixed_args a) = LENGTH (lh_pars (lh_owner a)) /\
        ALL (lh_scope (LENGTH ps)) (lh_fixed_args a)`;
  lh_check "LH_PAIR_INSTALLATIONS" LH_PAIR_INSTALLATIONS
    `!k:num->A->bool y r d u e old us qs r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0
       m cap fs ks hits wide vs packs out q roots bundles C0 C.
    let ps = lh_pars (HD fs) and pars = lh_pars (HD fs0) in
    lh_block_sources e /\ lh_register e /\
    lh_install old (LENGTH us) r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 /\
    lh_includes out0 e /\ LENGTH qs = LENGTH pars /\
    (!n. n < LENGTH qs ==> lh_eval k y r d (lh_feed lh_var qs n) = u n) /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_row_reading k y (lh_leval r o lh_actuals us) u vs0 C0 /\
    lh_row_reading k y r d vs C
    ==> !p z ys b.
        z IN lh_row_range vs0 /\ C0 p z ys /\ ~(b < LENGTH fs) /\
        lh_catalogue_prefix e wide vs b = lh_sub (lh_feed lh_var qs)
          (lh_inst (lh_actuals us) (lh_catalogue_call vs0 (FST p)))
        ==> b < LENGTH wide /\ lh_row_at vs0 (FST p) z (lh_row_tag vs0 z) /\
            ?z'. z' IN lh_row_range vs /\ lh_row_at vs b z' (lh_row_tag vs0 z) /\
               lh_row_ctor vs z' = lh_special_ctor ps us qs (lh_row_ctor vs0 z) /\
               C (b,SND p) z' ys`;
  lh_check "LH_READ_CURRENT" LH_READ_CURRENT
    `!k:num->A->bool raw handler limit l m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d
    ==> lh_row_reading k v r d vs (lh_written_at k u r d wide vs)`;
  lh_check "LH_READ_PAST" LH_READ_PAST
    `!k:num->A->bool raw next limit xs a ys fs ks hits wide vs packs q roots bundles
       w sigs m r cap ps us qs d x.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let b = lh_select_levels old a (MAP (lh_leval r) us) and n = LENGTH us in
    let c = lh_select_cap old a and pars = lh_pars (HD fs) in
    let u = lh_comparison_table k y old n b c fs wide pars (lh_height (HD fs)) vs ks q in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k y old /\
    lh_agrees (lh_vocab (lh_record_run [] l)) (lh_prefix_table k raw handler l) w /\
    lh_same_keys (lh_record_run [] l) sigs /\ ~MEM lh_templates sigs /\
    (!f. MEM f fs ==> lh_k52 sigs m r cap ps us qs f) /\
    FST a = lh_inductives n fs ks hits wide vs packs /\
    list_of_seq b n = MAP (lh_leval r) us /\
    lh_install old n b c fs ks hits wide vs packs (APPEND old (FST (SND a))) /\
    lh_renaming old n fs pars ks hits wide q roots bundles /\
    lh_walk_fields k y b (\t. lh_star k) pars (MAP (lh_eval k w r d) qs) x
    ==> lh_row_reading k w (lh_leval r o lh_actuals us) x vs (lh_written_at k u b x wide vs) /\
        LENGTH qs = LENGTH pars`;
  lh_check "LH_WRITTEN_PREFIX" LH_WRITTEN_PREFIX
    `!xs a ys.
    lh_includes (APPEND (lh_record_run [] xs) (FST (SND a)))
      (lh_record_run [] (APPEND xs (CONS a ys)))`;
  lh_check "LH_CURRENT_COPY_CONTEXT" LH_CURRENT_COPY_CONTEXT
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out gs us qs.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\ MEM (lh_nested gs us qs) ks
    ==> lh_agrees (lh_vocab e) w v /\ lh_same_keys e sigs /\ ~MEM lh_templates sigs /\
        (!f. MEM f gs ==> lh_k52 sigs m r cap ps us qs f)`;
  lh_check "LH_HISTORY_WRITTEN" LH_HISTORY_WRITTEN
    `!k:num->A->bool raw next limit xs a ys m r cap fs ks hits wide vs packs out q roots bundles zs d
       gs us qs ks0 hits0 wide0 vs0 packs0 q0 roots0 bundles0 x.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let r0 = lh_select_levels old a (MAP (lh_leval r) us) and n = LENGTH us in
    let c = lh_select_cap old a and pars = lh_pars (HD gs) in
    let u0 = lh_comparison_table k y old n r0 c gs wide0 pars (lh_height (HD gs)) vs0 ks0 q0 in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\ lh_ctor_data k y old /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ MEM (lh_nested gs us qs) ks /\
    FST a = lh_inductives n gs ks0 hits0 wide0 vs0 packs0 /\
    list_of_seq r0 n = MAP (lh_leval r) us /\
    lh_install old n r0 c gs ks0 hits0 wide0 vs0 packs0 (APPEND old (FST (SND a))) /\
    lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_walk_fields k y r0 (\t. lh_star k) pars (MAP (lh_eval k v r d) qs) x /\
    (!i. i < LENGTH qs ==> lh_eval k v r d (lh_feed lh_var qs i) = x i)
    ==> !p z fields b.
        z IN lh_row_range vs0 /\ lh_written_at k u0 r0 x wide0 vs0 p z fields /\
        ~(b < LENGTH fs) /\ lh_catalogue_prefix e wide vs b = lh_sub (lh_feed lh_var qs)
          (lh_inst (lh_actuals us) (lh_catalogue_call vs0 (FST p)))
        ==> b < LENGTH wide /\ lh_row_at vs0 (FST p) z (lh_row_tag vs0 z) /\
            ?z'. z' IN lh_row_range vs /\ lh_row_at vs b z' (lh_row_tag vs0 z) /\
               lh_row_ctor vs z' = lh_special_ctor ps us qs (lh_row_ctor vs0 z) /\
               lh_written_at k u r d wide vs (b,SND p) z' fields`;
  lh_check "LH_MIXED_PAIR" LH_MIXED_PAIR
    `!k:num->A->bool v0 x vs0 rows0 result0 C0 l0 v d vs rows result C l
     fs ps X P e wide qs us.
    let cs0 = lh_row_range vs0 and cs = lh_row_range vs in
    let old = lh_truth_rules k v0 x cs0 rows0 (lh_row_index vs0) result0 in
    let sys = lh_truth_rules k v d cs rows (lh_row_index vs) result in
    let copy = \i. ~(i < LENGTH (fs:lh_family list)) in
    let Z = lh_mix copy X P in
    oc_sizes k /\ 0 < l0 /\ (!j. j IN cs0 ==> lh_layout k v0 l0 x (rows0 j)) /\
    lh_predicate_presentation k v0 x cs0 rows0 (lh_row_index vs0) result0 (lh_generated old) C0 /\
    0 < l /\ (!j. j IN cs ==> lh_layout k v l d (rows j)) /\
    lh_predicate_presentation k v d cs rows (lh_row_index vs) result Z C /\
    (!p z fields b.
        z IN cs0 /\ C0 p z fields /\ copy b /\
        lh_catalogue_prefix e wide vs b = lh_sub (lh_feed lh_var qs)
          (lh_inst (lh_actuals us) (lh_catalogue_call vs0 (FST p)))
        ==> b < LENGTH wide /\ lh_row_at vs0 (FST p) z (lh_row_tag vs0 z) /\
            ?z'. z' IN cs /\ lh_row_at vs b z' (lh_row_tag vs0 z) /\
               lh_row_ctor vs z' = lh_special_ctor ps us qs (lh_row_ctor vs0 z) /\
               C (b,SND p) z' fields)
    ==> !w b.
        let p = lh_out old w and z = lh_row_number k w in
        lh_applicable old w /\ copy b /\
        lh_catalogue_prefix e wide vs b = lh_sub (lh_feed lh_var qs)
          (lh_inst (lh_actuals us) (lh_catalogue_call vs0 (FST p)))
        ==> b < LENGTH wide /\ z IN cs0 /\ lh_row_at vs0 (FST p) z (lh_row_tag vs0 z) /\
          ?fields z'.
            let t = lh_field_tuple k (rows z') fields in
            let w' = lh_pair k (lh_nat k z') t in
            C0 p z fields /\ lh_match_given k (rows0 z) (SND (lh_unpair k w)) fields /\
            lh_field_tuple k (rows0 z) fields = SND (lh_unpair k w) /\
            z' IN cs /\ lh_row_at vs b z' (lh_row_tag vs0 z) /\
            lh_row_ctor vs z' = lh_special_ctor ps us qs (lh_row_ctor vs0 z) /\
            C (b,SND p) z' fields /\ lh_row_number k w' = z' /\ SND (lh_unpair k w') = t /\
            t IN lh_choices k v d (rows z') /\ lh_enabled sys w' /\
            lh_out sys w' = (b,SND p) /\ lh_needs sys w' Z`;
  lh_check "LH_MIXED_COPY_ROWS" LH_MIXED_COPY_ROWS
    `!k:num->A->bool raw next limit xs a ys m r cap fs ks hits wide vs packs out q roots bundles zs d
       gs us qs ks0 hits0 wide0 vs0 packs0 q0 roots0 bundles0 x.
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
    let Z = lh_mix copy X P in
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
    lh_predicate_presentation k ev0 x cs0 rows0 (lh_row_index vs0) result0 (lh_generated prev) C0
    ==> !witness b.
        let p = lh_out prev witness and z = lh_row_number k witness in
        lh_applicable prev witness /\ copy b /\
        lh_catalogue_prefix e wide vs b = lh_sub (lh_feed lh_var qs)
          (lh_inst (lh_actuals us) (lh_catalogue_call vs0 (FST p)))
        ==> b < LENGTH wide /\ z IN cs0 /\ lh_row_at vs0 (FST p) z (lh_row_tag vs0 z) /\
          ?fields z'.
            let t = lh_field_tuple k (rows z') fields in
            let w' = lh_pair k (lh_nat k z') t in
            C0 p z fields /\ lh_match_given k (rows0 z) (SND (lh_unpair k witness)) fields /\
            lh_field_tuple k (rows0 z) fields = SND (lh_unpair k witness) /\
            z' IN cs /\ lh_row_at vs b z' (lh_row_tag vs0 z) /\
            lh_row_ctor vs z' = lh_special_ctor ps us qs (lh_row_ctor vs0 z) /\
            C (b,SND p) z' fields /\ lh_row_number k w' = z' /\ SND (lh_unpair k w') = t /\
            t IN lh_choices k ev d (rows z') /\ lh_enabled sys w' /\
            lh_out sys w' = (b,SND p) /\ lh_needs sys w' Z`;;
