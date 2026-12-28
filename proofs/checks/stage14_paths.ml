(* Audit every closed result and compare each proved statement. *)
let () =
  let results =
    [LH_HEADER_MARK; LH_HEADER_MARK_MASK; LH_HEADER_MARK_STEP; LH_PARAMETER_MARKS;
     LH_CLEAR_APPEND; LH_MARKED_SCOPE; LH_INPUT_ROUTE; LH_ARG_COUNT; LH_MARKED_END;
     LH_EMPTY_PUSH; LH_MARKED_INPUT; LH_ROUTE_SAMPLE; LH_SAMPLE_ROUTE; LH_EXPOSURE_PAST;
     LH_RETRACE_DISCOVERED; LH_ROUTE_PAST; LH_MARKED_CHILD; LH_BRANCH_AT; LH_SLOT_PORT;
     LH_PORT_SLOT; LH_BRANCH_BOUND; LH_BOUNDED_SAMPLE_VALID; LH_PRIOR_BRANCH;
     LH_TRUTH_POSITION; LH_ROUTE_MATCH; LH_MATCHED_INPUT; LH_PREDICATE_PATHS] in
  if List.length results <> 27 || List.length (List.sort_uniq compare results) <> 27
  then failwith "Stage 14 paths inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 paths result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_HEADER_MARK_MASK" LH_HEADER_MARK_MASK
    `!m k:num->A->bool N b a n.
    lh_mask N a (lh_header_mark k N b a n m) = lh_header_mark k N b a n m`;
  lh_check "LH_HEADER_MARK_STEP" LH_HEADER_MARK_STEP
    `!k:num->A->bool N b a n m x s.
    ~N a /\ lh_admissible N x s ==>
    lh_ask (lh_header_mark k N b a n (SUC m)) x s =
    lh_header_mark k N b (lh_app k a x) n m`;
  lh_check "LH_PARAMETER_MARKS" LH_PARAMETER_MARKS
    `!xs k:num->A->bool w r N J G d h f b n.
    (!i. lh_admissible N (d i) (h i)) /\
    lh_clear N (lh_eval k w r d) f xs /\
    lh_notes k w r N J G d h f =
      lh_header_mark k N b (lh_eval k w r d f) n (LENGTH xs)
    ==> lh_notes k w r N J G d h (lh_apps f xs) =
        lh_marker k N b [] (lh_eval k w r d (lh_apps f xs)) n`;
  lh_check "LH_CLEAR_APPEND" LH_CLEAR_APPEND
    `!xs N:A->bool E f ys.
    lh_clear N E f (APPEND xs ys) ==>
    lh_clear N E f xs /\ lh_clear N E (lh_apps f xs) ys`;
  lh_check "LH_ARG_COUNT" LH_ARG_COUNT
    `!es p q g c u xs ys js ts.
    lh_arg_trace p q g c u xs ys es js ts ==> LENGTH js = LENGTH es`;
  lh_check "LH_MARKED_END" LH_MARKED_END
    `!k:num->A->bool w e m r cap fs ps N J G label q g c u i js a ts d x l.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_marked_scope k w e m r cap fs ps N J G label /\ lh_binders g /\ lh_fits k w r g d /\
    lh_path (lh_derives e m r cap) g x a (lh_sort_tm l) /\
    lh_endpoint_trace e m r cap (lh_derives e m r cap) q fs ps g c u i js a ts
    ==> lh_exposure k w r N J G d (\j. {}) x
          (lh_input_route k (lh_eval k w r) (d o u) [] ts (label i)) 0`;
  lh_check "LH_EMPTY_PUSH" LH_EMPTY_PUSH
    `lh_push ({}:A->bool) (\j. {}) = (\j. {})`;
  lh_check "LH_MARKED_INPUT" LH_MARKED_INPUT
    `!bs k:num->A->bool w e m r cap fs ps N J G label q h g c u a i js ds ts d.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_marked_scope k w e m r cap fs ps N J G label /\ lh_binders g /\ lh_fits k w r g d /\
    lh_input_trace e m r cap (lh_derives e m r cap) q fs ps h g c u a bs i js ds ts
    ==> lh_exposure k w r N J G d (\j. {}) a
          (lh_input_route k (lh_eval k w r) (d o u) ds ts (label i)) (LENGTH bs)`;
  lh_check "LH_ROUTE_SAMPLE" LH_ROUTE_SAMPLE
    `!ds k:num->A->bool v d h ts b xs cs j js.
    oc_sizes k /\ lh_bounded k v h d ds /\
    lh_input_route k v d ds ts b xs cs j js
    ==> ALL (lh_valid k) xs /\ lh_tuple k xs IN lh_samples k v d ds /\
        j = b /\ js = MAP (v (lh_extend_tuple k d (lh_tuple k xs))) ts`;
  lh_check "LH_SAMPLE_ROUTE" LH_SAMPLE_ROUTE
    `!ds k:num->A->bool v d h ts b y.
    oc_sizes k /\ lh_bounded k v h d ds /\ y IN lh_samples k v d ds
    ==> ?xs cs. y = lh_tuple k xs /\ ALL (lh_valid k) xs /\
          lh_input_route k v d ds ts b xs cs b (MAP (v (lh_extend_tuple k d y)) ts)`;
  lh_check "LH_EXPOSURE_PAST" LH_EXPOSURE_PAST
    `!n k:num->A->bool w r N J G d h t R C P.
    lh_exposure k w r N J G d h t R n /\
    (!xs cs b js. R xs cs b js ==> ?i. C i b /\ P i xs cs js)
    ==> lh_past k w r N J G d h t C P n`;
  lh_check "LH_RETRACE_DISCOVERED" LH_RETRACE_DISCOVERED
    `!e s p q fs ps keys hits names old t n.
    lh_discovery e s p q fs ps keys hits /\ SND p = LENGTH ps /\
    (!gs us qs f d xs. MEM (lh_nested gs us qs) keys /\
       MEM (lh_found (lh_nested gs us qs) f d xs) hits ==>
       MEM (q (lh_nested gs us qs) f) names /\
       old (q (lh_nested gs us qs) f) = (f,us,qs)) /\
    lh_absent names t /\
    (!u. MEM u (FST (lh_walk e s p q n [] [] t)) ==> MEM u hits)
    ==> lh_retraced t (lh_unwrite (lh_back names old (SND p)) n [] (SND (lh_walk e s p q n [] [] t)))`;
  lh_check "LH_ROUTE_PAST" LH_ROUTE_PAST
    `!k:num->A->bool w r N J G d h t v u ds ts b n l i R.
     oc_sizes k /\ lh_bounded k v l u ds /\
     lh_exposure k w r N J G d h t (lh_input_route k v u ds ts b) n /\
     (!y. y IN lh_samples k v u ds ==> (i,MAP (v (lh_extend_tuple k u y)) ts) IN R)
     ==> lh_past k w r N J G d h t (\j a. j = i /\ a = b)
          (\j xs cs js. (j,js) IN R) n`;
  lh_check "LH_MARKED_CHILD" LH_MARKED_CHILD
    `!k:num->A->bool w0 r0 N0 J0 G0 d0 h0 w r N J G d h t earlier later s
     paint0 paint names W R public i v u ds ts b n l Q m xs cs j js.
    lh_retraced t earlier /\ lh_retraced (lh_sub s t) later /\
    lh_exposure k w0 r0 N0 J0 G0 d0 h0 (paint0 earlier) (lh_input_route k v u ds ts b) n /\
    lh_exposure k w r N J G d h (paint later) Q m /\
    lh_notes k w0 r0 N0 J0 G0 d0 h0 (paint0 earlier) =
      lh_notes k w r N J G d h (paint later) /\
    oc_sizes k /\ lh_bounded k v l u ds /\
    (!y. y IN lh_samples k v u ds ==> (i,MAP (v (lh_extend_tuple k u y)) ts) IN R) /\
    public b = lh_sub s (W i) /\ Q xs cs j js
    ==> lh_child_trace k names s W R (public j) js`;
  lh_check "LH_SLOT_PORT" LH_SLOT_PORT
    `!zs k:num->A->bool v d x n u i es ts y j.
     oc_sizes k /\ lh_branch_at k d zs x n u i es ts /\
     lh_valid k y /\ y IN lh_samples k v u es
     ==> lh_pair k (lh_nat k (j + n)) y IN lh_ports k v d zs j x /\
         lh_port_target k v d zs j x (lh_pair k (lh_nat k (j + n)) y) =
         (i,MAP (v (lh_extend_tuple k u y)) ts)`;
  lh_check "LH_PORT_SLOT" LH_PORT_SLOT
    `!zs k:num->A->bool v d x j p.
     p IN lh_ports k v d zs j x ==>
     ?n u i es ts y. lh_branch_at k d zs x n u i es ts /\
        y IN lh_samples k v u es /\ p = lh_pair k (lh_nat k (j + n)) y`;
  lh_check "LH_BRANCH_BOUND" LH_BRANCH_BOUND
    `!zs k:num->A->bool v l d x n u i es ts.
    oc_sizes k /\ 0 < l /\ lh_layout k v l d zs /\ x IN lh_choices k v d zs /\
    lh_branch_at k d zs x n u i es ts
    ==> lh_bounded k v l u es`;
  lh_check "LH_BOUNDED_SAMPLE_VALID" LH_BOUNDED_SAMPLE_VALID
    `!k:num->A->bool v l u es y.
    oc_sizes k /\ lh_bounded k v l u es /\ y IN lh_samples k v u es
    ==> lh_valid k y`;
  lh_check "LH_PRIOR_BRANCH" LH_PRIOR_BRANCH
    `!k:num->A->bool v d cs rows owner result w n u i es ts l.
    oc_sizes k /\ lh_bounded k v l u es /\
    lh_branch_at k d (rows (lh_row_number k w)) (SND (lh_unpair k w)) n u i es ts
    ==> !y. y IN lh_samples k v u es ==>
        (i,MAP (v (lh_extend_tuple k u y)) ts) IN
        lh_prior_inputs (lh_truth_rules k v d cs rows owner result) w`;
  lh_check "LH_TRUTH_POSITION" LH_TRUTH_POSITION
    `!k:num->A->bool v d cs rows owner result w l p.
    oc_sizes k /\ 0 < l /\ lh_layout k v l d (rows (lh_row_number k w)) /\
    SND (lh_unpair k w) IN lh_choices k v d (rows (lh_row_number k w)) /\
    p IN lh_positions (lh_truth_rules k v d cs rows owner result) w
    ==> ?n u i es ts y.
       lh_branch_at k d (rows (lh_row_number k w)) (SND (lh_unpair k w)) n u i es ts /\
       lh_bounded k v l u es /\ y IN lh_samples k v u es /\
       p = lh_pair k (lh_nat k n) y /\
       lh_input_at (lh_truth_rules k v d cs rows owner result) w p =
           (i,MAP (v (lh_extend_tuple k u y)) ts)`;
  lh_check "LH_MATCHED_INPUT" LH_MATCHED_INPUT
    `!k:num->A->bool v0 d0 cs0 rows0 owner0 result0 w0 names s W z v u ds ts l' y.
    oc_sizes k /\ lh_bounded k v l' u ds /\ y IN lh_samples k v u ds /\
    lh_route_match k v0 d0 rows0 w0 names s W z v u ds ts
    ==> lh_child_trace k names s W
         (lh_prior_inputs (lh_truth_rules k v0 d0 cs0 rows0 owner0 result0) w0)
         z (MAP (v (lh_extend_tuple k u y)) ts)`;
  lh_check "LH_PREDICATE_PATHS" LH_PREDICATE_PATHS
    `!k:num->A->bool v0 d0 cs0 rows0 owner0 result0 w0 names s W c prefix
     v d cs rows owner result w l.
    oc_sizes k /\ 0 < l /\ lh_layout k v l d (rows (lh_row_number k w)) /\
    SND (lh_unpair k w) IN lh_choices k v d (rows (lh_row_number k w)) /\
    (!n u i es ts.
        lh_branch_at k d (rows (lh_row_number k w)) (SND (lh_unpair k w)) n u i es ts /\
        c i /\ ~(lh_samples k v u es = {})
        ==> lh_route_match k v0 d0 rows0 w0 names s W (prefix i) v u es ts)
    ==> let sys = lh_truth_rules k v d cs rows owner result in
        let old = lh_truth_rules k v0 d0 cs0 rows0 owner0 result0 in
        !p. p IN lh_positions sys w /\ c (FST (lh_input_at sys w p))
            ==> lh_child_trace k names s W (lh_prior_inputs old w0)
                (prefix (FST (lh_input_at sys w p))) (SND (lh_input_at sys w p))`;;
