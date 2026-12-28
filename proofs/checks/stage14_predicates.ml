(* Audit every closed result and compare each proved statement. *)
let () =
  let results =
    [LH_FROZEN_TRUTH; LH_COPY_TRUTHS; LH_MIX_CODES; LH_BOUND_PREFIX; LH_FILLED_WRITTEN;
     LH_PREDICATE_COPIES; LH_TRUTH_DOMAIN; LH_LOADED_TRUTHS; LH_RESTORE_PREDICATE] in
  if List.length results <> 9 || List.length (List.sort_uniq compare results) <> 9
  then failwith "Stage 14 predicates inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 predicates result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_FROZEN_TRUTH" LH_FROZEN_TRUTH
    `!k:num->A->bool sys c P.
    let X = lh_generated sys DIFF lh_copy_mask c in
    oc_sizes k /\ lh_public_closed sys c X P /\ lh_copy_data k sys c X P
    ==> lh_generated sys INTER lh_copy_mask c = P /\
        lh_generated sys = lh_mix c X P /\
        (!R. (!w. lh_enabled sys w /\ lh_needs sys w (lh_mix c X P) /\
                 (!p. p IN lh_positions sys w ==> R (lh_input_at sys w p))
                 ==> R (lh_out sys w))
             ==> !q. q IN lh_mix c X P ==> R q)`;
  lh_check "LH_MIX_CODES" LH_MIX_CODES
    `!k:num->A->bool sys c code.
    let X = lh_generated (sys:(num,A,A list,A)lh_system) DIFF lh_copy_mask c in
    let P = lh_copy_truths k c code in
    oc_sizes k /\ (!q. code q IN lh_class k 0) /\
    (!q. ~c (FST q) ==> code q = lh_prp k (q IN lh_generated sys))
    ==> !q. lh_prp k (q IN lh_mix c X P) = code q`;
  lh_check "LH_BOUND_PREFIX" LH_BOUND_PREFIX
    `!f us a.
    let p = lh_apply (lh_const_tm f us) (lh_var 0) in
    let t = lh_pi_tm (lh_sort_tm a) (lh_apply (lh_const_tm f us) (lh_var 1)) in
    let u = lh_pi_tm (lh_sort_tm a) p in
    lh_under 0 t p /\ ~lh_piece p t /\ ~lh_under 0 u p /\ lh_piece p u`;
  lh_check "LH_FILLED_WRITTEN" LH_FILLED_WRITTEN
    `!k:num->A->bool w v e exp m r cap wide ps h vs d code Z s.
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap wide ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m wide ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\
    (!j. j IN lh_row_range vs ==> lh_layout k ev (SUC cap) d (rows j)) /\
    (!q. lh_prp k (q IN Z) = code q) /\
    s IN lh_shape_set k ev d (lh_row_range vs) rows /\ lh_filled k ev d rows s Z
    ==> lh_row_number k s IN lh_row_range vs /\
         ?ys. lh_written_at k v r d wide vs
           (lh_shape_index k ev d (lh_row_index vs) result s) (lh_row_number k s) ys`;
  lh_check "LH_PREDICATE_COPIES" LH_PREDICATE_COPIES
    `!k:num->A->bool w v e exp m r cap wide ps h vs d code c.
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let sys = lh_truth_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result in
    let direct = lh_pred_header k ev d (lh_row_range vs) rows (lh_row_index vs) result in
    let X = lh_generated sys DIFF lh_copy_mask c and P = lh_copy_truths k c code in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k w e m r cap /\ lh_realization k v e m r cap /\
    lh_realization k v exp m r cap /\ lh_check_families e m r cap wide ps h /\
    lh_fits k w r ps d /\ lh_fits k v r ps d /\ lh_completes k v r m wide ps d code /\
    (!q. code q IN lh_class k 0) /\ lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ lh_leval r h = 0 /\
    (!q. ~c (FST q) ==> code q = direct q) /\
    (!q j ys. lh_index_domain k w r d wide q /\ c (FST q) /\ j IN lh_row_range vs /\
              lh_written_at k v r d wide vs q j ys ==> lh_star k IN lh_el k (code q)) /\
    lh_copy_data k sys c X P
    ==> (!q. direct q = code q) /\ lh_generated sys = lh_mix c X P /\
        (!R. (!a. lh_enabled sys a /\ lh_needs sys a (lh_mix c X P) /\
                 (!p. p IN lh_positions sys a ==> R (lh_input_at sys a p))
                 ==> R (lh_out sys a))
             ==> !q. q IN lh_mix c X P ==> R q)`;
  lh_check "LH_TRUTH_DOMAIN" LH_TRUTH_DOMAIN
    `!k:num->A->bool ev d cs rows owner result D.
    (!s. s IN lh_shape_set k ev d cs rows ==>
         D (lh_shape_index k ev d owner result s))
    ==> !z. lh_star k IN lh_el k (lh_pred_header k ev d cs rows owner result z) /\
            oc_sizes k ==> D z`;
  lh_check "LH_LOADED_TRUTHS" LH_LOADED_TRUTHS
    `!k:num->A->bool w v e m r cap wide ps h d xs fallback pub c.
    let D = lh_index_domain k w r d wide in
    let code = lh_loaded_code k v r m wide xs d fallback in
    lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_check_families e m r cap wide ps h /\
    (!z. lh_star k IN lh_el k (fallback z) ==> D z) /\
    (!z. D z ==> code z = pub z)
    ==> lh_copy_truths k c code =
          {z | D z /\ c (FST z) /\ lh_star k IN lh_el k (pub z)}`;
  lh_check "LH_RESTORE_PREDICATE" LH_RESTORE_PREDICATE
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
    ==> (!z. D z ==> lh_descriptor_code k w v e m r cap wide ps h vs d z = pub z) /\
        lh_generated sys = lh_mix copy X P /\
        (!R. (!a. lh_enabled sys a /\ lh_needs sys a (lh_mix copy X P) /\
                 (!p. p IN lh_positions sys a ==> R (lh_input_at sys a p))
                 ==> R (lh_out sys a))
             ==> !z. z IN lh_mix copy X P ==> R z)`;;
