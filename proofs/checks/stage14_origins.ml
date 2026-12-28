(* Audit every closed result and compare each proved statement. *)
let () =
  let results =
    [LH_POSITION_ORIGIN; LH_MATCHED_ORIGINS; LH_PAD_CATALOGUE; LH_PAD_NO_MATCH] in
  if List.length results <> 4 || List.length (List.sort_uniq compare results) <> 4
  then failwith "Stage 14 origins inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 origins result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_POSITION_ORIGIN" LH_POSITION_ORIGIN
    `!k:num->A->bool v0 d0 cs0 rows0 owner0 result0 w0 names s W c prefix
     v d cs rows owner result w l.
    oc_sizes k /\ 0 < l /\ lh_layout k v l d (rows (lh_row_number k w)) /\
    SND (lh_unpair k w) IN lh_choices k v d (rows (lh_row_number k w)) /\
    (!n u i es ts y.
        lh_branch_at k d (rows (lh_row_number k w)) (SND (lh_unpair k w)) n u i es ts /\
        c i /\ y IN lh_samples k v u es
        ==> lh_child_origin names s W
             (lh_prior_inputs (lh_truth_rules k v0 d0 cs0 rows0 owner0 result0) w0)
             (prefix i) (MAP (v (lh_extend_tuple k u y)) ts))
    ==> let sys = lh_truth_rules k v d cs rows owner result in
        let old = lh_truth_rules k v0 d0 cs0 rows0 owner0 result0 in
        !p. p IN lh_positions sys w /\ c (FST (lh_input_at sys w p))
            ==> lh_child_origin names s W (lh_prior_inputs old w0)
                (prefix (FST (lh_input_at sys w p))) (SND (lh_input_at sys w p))`;
  lh_check "LH_MATCHED_ORIGINS" LH_MATCHED_ORIGINS
    `!k:num->A->bool v0 d0 cs0 rows0 owner0 result0 C0 l0 v d cs rows owner result C l
     c X P prefix names s W.
    let old = lh_truth_rules k v0 d0 cs0 rows0 owner0 result0 in
    let sys = lh_truth_rules k v d cs rows owner result in
    oc_sizes k /\ 0 < l0 /\ (!j. j IN cs0 ==> lh_layout k v0 l0 d0 (rows0 j)) /\
    lh_predicate_presentation k v0 d0 cs0 rows0 owner0 result0 (lh_generated old) C0 /\
    0 < l /\ (!j. j IN cs ==> lh_layout k v l d (rows j)) /\
    lh_predicate_presentation k v d cs rows owner result (lh_mix c X P) C /\
    (!w b ys.
       lh_applicable old w /\ c b /\ prefix b = lh_sub s (W (FST (lh_out old w))) /\
       lh_row_number k w IN cs0 /\ C0 (lh_out old w) (lh_row_number k w) ys /\
       lh_match_given k (rows0 (lh_row_number k w)) (SND (lh_unpair k w)) ys /\
       lh_field_tuple k (rows0 (lh_row_number k w)) ys = SND (lh_unpair k w)
       ==> ?j. j IN cs /\ C (b,SND (lh_out old w)) j ys /\
          (!n u i es ts y.
             lh_branch_at k d (rows j) (lh_field_tuple k (rows j) ys) n u i es ts /\
             c i /\ y IN lh_samples k v u es
             ==> lh_child_origin names s W (lh_prior_inputs old w)
                   (prefix i) (MAP (v (lh_extend_tuple k u y)) ts)))
    ==> lh_replay_origins sys c X P prefix names s W old`;
  lh_check "LH_PAD_CATALOGUE" LH_PAD_CATALOGUE
    `!k:num->A->bool w r d c prefix D l g.
    (!a. l <= a ==> D a = {}) /\
    (!a. c a /\ a < l ==> ?f us x xs.
       prefix a = lh_call f us (CONS x xs) /\
       !js. js IN D a ==>
         lh_to_prop k (lh_eval k w r d (lh_const_tm f us))
           (APPEND (MAP (lh_eval k w r d) (CONS x xs)) js))
    ==> lh_catalogue k (lh_eval k w r d) c
          (\a. if a < l then prefix a else lh_call g [] [lh_var 0]) D`;
  lh_check "LH_PAD_NO_MATCH" LH_PAD_NO_MATCH
    `!l g prefix b t.
    lh_absent [g] t /\
    (if b < l then prefix b else lh_call g [] [lh_var 0]) = t
    ==> b < l /\ prefix b = t`;;
