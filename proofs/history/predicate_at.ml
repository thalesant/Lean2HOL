(* Retain the entire predicate result at each installed reading. *)
let LH_PREDICATE_AT = new_definition
 `lh_predicate_at (k:num->A->bool) w e m r cap fs ks wide vs q xs d <=>
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let sys = lh_truth_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result in
    let D = lh_index_domain k w r d wide in
    let pub = lh_public_code k u r d vs in
    (!j. j IN lh_row_range vs ==> lh_layout k ev (SUC cap) d (rows j)) /\
        lh_predicate_presentation k ev d (lh_row_range vs) rows (lh_row_index vs)
           result (lh_generated sys) (lh_written_at k u r d wide vs) /\
        (!z. z IN lh_generated sys <=>
             ?j ys. j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys) /\
        (!z. D z ==> pub z = lh_prp k (z IN lh_generated sys)) /\
        (!i js y. i < LENGTH fs /\ lh_index_domain k w r d fs (i,js) /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
        ==> lh_local_predicate k js (lh_ctor_meanings k y r d (EL i fs))
             (lh_run_args k (y (lh_global (lh_name (EL i fs)) (list_of_seq r m)) []) (APPEND xs js)))`;;

let LH_PREDICATE_COMPLETE = new_definition
 `lh_predicate_complete (k:num->A->bool) w e <=>
    !m r cap fs ks hits wide vs packs out q roots bundles xs d.
      lh_install e m r cap fs ks hits wide vs packs out /\
      lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
      lh_walk_fields k w r (\i. lh_star k) (lh_pars (HD fs)) xs d /\
      lh_leval r (lh_height (HD fs)) = 0
      ==> lh_predicate_at k w e m r cap fs ks wide vs q xs d`;;

let LH_OBSERVED_BLOCK = new_definition
 `lh_observed_block (k:num->A->bool) raw next l m r cap fs ks hits wide vs q d <=>
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    !xs a ys gs us qs ks0 hits0 wide0 vs0 packs0 q0 roots0 bundles0 x f.
      let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
      let r0 = lh_select_levels old a (MAP (lh_leval r) us) and n = LENGTH us in
      let c = lh_select_cap old a and pars = lh_pars (HD gs) in
      let u0 = lh_comparison_table k y old n r0 c gs wide0 pars (lh_height (HD gs)) vs0 ks0 q0 in
      l = APPEND xs (CONS a ys) /\ MEM (lh_nested gs us qs) ks /\ MEM f gs /\
      FST a = lh_inductives n gs ks0 hits0 wide0 vs0 packs0 /\
      list_of_seq r0 n = MAP (lh_leval r) us /\
      lh_install old n r0 c gs ks0 hits0 wide0 vs0 packs0 (APPEND old (FST (SND a))) /\
      lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
      lh_walk_fields k y r0 (\t. lh_star k) pars (MAP (lh_eval k v r d) qs) x /\
      (!i. i < LENGTH qs ==> lh_eval k v r d (lh_feed lh_var qs i) = x i) /\
      lh_leval r0 (lh_height (HD gs)) = 0
      ==> lh_observed_copies k u0 u x r d (lh_feed lh_var qs) (lh_actuals us)
          old n r0 c gs hits0 wide0 vs0 q0 e m cap fs hits wide vs q (lh_call_mask l fs (lh_name f))`;;
