(* Audit every closed result and compare each proved statement. *)
let () =
  let results =
    [LH_PRESENTED_CASES; LH_NO_TRUE_COPIES; LH_EMPTY_PUBLIC; LH_RETAIN_PREDICATE;
     LH_PREDICATE_UNNESTED; LH_LOCAL_PREDICATE; LH_PREDICATE_ROWS; LH_PREDICATE_EXPORT;
     LH_PREDICATE_INTROS; LH_PREDICATE_TRANSFER] in
  if List.length results <> 10 || List.length (List.sort_uniq compare results) <> 10
  then failwith "Stage 14 publication inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 publication result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PRESENTED_CASES" LH_PRESENTED_CASES
    `!k:num->A->bool v d cs rows owner result C l.
    let sys = lh_truth_rules k v d cs rows owner result in
    oc_sizes k /\ 0 < l /\ (!j. j IN cs ==> lh_layout k v l d (rows j)) /\
    lh_predicate_presentation k v d cs rows owner result (lh_generated sys) C
    ==> !q. q IN lh_generated sys <=> ?j ys. j IN cs /\ C q j ys`;
  lh_check "LH_NO_TRUE_COPIES" LH_NO_TRUE_COPIES
    `!k:num->A->bool sys c X. lh_copy_data k sys c X {}`;
  lh_check "LH_EMPTY_PUBLIC" LH_EMPTY_PUBLIC
    `!k:num->A->bool sys c X P. P = {} ==> lh_copy_data k sys c X P`;
  lh_check "LH_RETAIN_PREDICATE" LH_RETAIN_PREDICATE
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let sys = lh_truth_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result in
    let D = lh_index_domain k w r d wide and copy = \i. ~(i < LENGTH fs) in
    let pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | D z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_leval r h = 0 /\
    (!z j ys. D z /\ copy (FST z) /\ j IN lh_row_range vs /\
              lh_written_at k u r d wide vs z j ys ==> lh_star k IN lh_el k (pub z)) /\
    lh_copy_data k sys copy X P
    ==> (!j. j IN lh_row_range vs ==> lh_layout k ev (SUC cap) d (rows j)) /\
        lh_predicate_presentation k ev d (lh_row_range vs) rows (lh_row_index vs)
           result (lh_generated sys) (lh_written_at k u r d wide vs) /\
        (!z. z IN lh_generated sys <=>
             ?j ys. j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys) /\
        (!z. D z ==> pub z = lh_prp k (z IN lh_generated sys))`;
  lh_check "LH_PREDICATE_UNNESTED" LH_PREDICATE_UNNESTED
    `!k:num->A->bool w e m r cap fs hits wide vs packs out xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs [] hits wide vs packs out /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_leval r h = 0
    ==> ?q roots bundles.
        lh_renaming e m fs ps [] hits wide q roots bundles /\
        let u = lh_comparison_table k w e m r cap fs wide ps h vs [] q in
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
        (!z. D z ==> pub z = lh_prp k (z IN lh_generated sys))`;
  lh_check "LH_PREDICATE_ROWS" LH_PREDICATE_ROWS
    `!k:num->A->bool u r d wide vs i js value.
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ i < LENGTH wide
    ==> (lh_local_predicate k js (lh_ctor_meanings k u r d (EL i wide)) value <=>
          value = lh_prp k (?j ys. j IN lh_row_range vs /\
                        lh_written_at k u r d wide vs (i,js) j ys))`;
  lh_check "LH_PREDICATE_EXPORT" LH_PREDICATE_EXPORT
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let sys = lh_truth_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result in
    let D = lh_index_domain k w r d wide in
    let pub = lh_public_code k u r d vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_leval r h = 0 /\
    (!z. z IN lh_generated sys <=>
             ?j ys. j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys) /\
    (!z. D z ==> pub z = lh_prp k (z IN lh_generated sys))
    ==> !i js y. i < LENGTH fs /\ lh_index_domain k w r d fs (i,js) /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
        ==> lh_local_predicate k js (lh_ctor_meanings k y r d (EL i fs))
             (lh_run_args k (y (lh_global (lh_name (EL i fs)) (list_of_seq r m)) []) (APPEND xs js))`;
  lh_check "LH_PREDICATE_INTROS" LH_PREDICATE_INTROS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let pub = lh_public_code k u r d vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_block_sources e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ l = 0 /\
    (!z. D z /\ LENGTH fs <= FST z ==>
         lh_local_predicate k (SND z) (lh_owner_meanings k u r d (EL (FST z) vs)) (pub z))
    ==> !z j ys. D z /\ ~(FST z < LENGTH fs) /\ j IN lh_row_range vs /\
                 lh_written_at k u r d wide vs z j ys ==> lh_star k IN lh_el k (pub z)`;
  lh_check "LH_PREDICATE_TRANSFER" LH_PREDICATE_TRANSFER
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let sys = lh_truth_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result in
    let D = lh_index_domain k w r d wide and copy = \i. ~(i < LENGTH fs) in
    let pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | D z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_block_sources e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_leval r h = 0 /\
    (!z. D z /\ LENGTH fs <= FST z ==>
         lh_local_predicate k (SND z) (lh_owner_meanings k u r d (EL (FST z) vs)) (pub z)) /\
    lh_copy_data k sys copy X P
    ==> (!j. j IN lh_row_range vs ==> lh_layout k ev (SUC cap) d (rows j)) /\
        lh_predicate_presentation k ev d (lh_row_range vs) rows (lh_row_index vs)
           result (lh_generated sys) (lh_written_at k u r d wide vs) /\
        (!z. z IN lh_generated sys <=>
             ?j ys. j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys) /\
        (!z. D z ==> pub z = lh_prp k (z IN lh_generated sys)) /\
        (!i js y. i < LENGTH fs /\ lh_index_domain k w r d fs (i,js) /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
        ==> lh_local_predicate k js (lh_ctor_meanings k y r d (EL i fs))
             (lh_run_args k (y (lh_global (lh_name (EL i fs)) (list_of_seq r m)) []) (APPEND xs js)))`;;
