(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_CUT_ADDRESSES; LH_PAINT_FRAME; LH_RESIDUAL_STEPS;
     LH_CARRIES; LH_DESCENT_DATA; LH_SOURCE_INDEX_COUNT;
     LH_INSTALL_INDEX_COUNT; LH_MATCHED_INDEX_COUNT; LH_COMPACT_COUNT;
     LH_GHOST_MARK; LH_READ_ENDPOINT; LH_COMPACT_STOP;
     LH_PAINT_EXTEND; LH_RESIDUAL_CHAIN; LH_CARRY_PATH;
     LH_FOLLOW_PI; LH_CARRY_PI; LH_DESCENT_PATH;
     LH_DESCENT_PLAIN; LH_DESCENT_PI; LH_DESCENT_STOP;
     LH_PLAIN_NO_SAMPLE; LH_DESCENT_ROUTE; LH_FIELD_ALTERNATIVES;
     LH_FIELD_ROUTE; LH_ROUTE_PRIOR; LH_HISTORY_SAMPLE_DESCENT] in
  if List.length results <> 27 || List.length (List.sort_uniq compare results) <> 27
  then failwith "stage 14 sample_descent inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 sample_descent result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_SOURCE_INDEX_COUNT" LH_SOURCE_INDEX_COUNT
    `!a. lh_source_view a
    ==> LENGTH (lh_indices (lh_spec a)) = LENGTH (lh_indices (lh_owner a))`;
  lh_check "LH_INSTALL_INDEX_COUNT" LH_INSTALL_INDEX_COUNT
    `!e m r cap fs ks hits wide vs packs out q roots bundles i.
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\ i < LENGTH wide
    ==> i < LENGTH vs /\
        LENGTH (lh_indices (EL i wide)) = LENGTH (lh_indices (lh_owner (EL i vs)))`;
  lh_check "LH_MATCHED_INDEX_COUNT" LH_MATCHED_INDEX_COUNT
    `!e old us qs r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 q0 roots0 bundles0
       m r cap fs ks hits wide vs packs out q roots bundles i b.
    lh_register e /\ lh_includes out0 e /\
    lh_install old (LENGTH us) r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 /\
    lh_renaming old (LENGTH us) fs0 (lh_pars (HD fs0)) ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    i < LENGTH wide0 /\ LENGTH fs <= b /\
    lh_catalogue_prefix e wide vs b = lh_sub (lh_feed lh_var qs)
      (lh_inst (lh_actuals us) (lh_catalogue_call vs0 i))
    ==> b < LENGTH wide /\ lh_owner (EL b vs) = lh_owner (EL i vs0) /\
        LENGTH (lh_indices (EL b wide)) = LENGTH (lh_indices (EL i wide0))`;
  lh_check "LH_COMPACT_COUNT" LH_COMPACT_COUNT
    `!es p q g c u xs ys js. lh_compact_args p q g c u xs ys es js
    ==> LENGTH js = LENGTH es`;
  lh_check "LH_GHOST_MARK" LH_GHOST_MARK
    `!k:num->A->bool w r N J G d h g tag n.
     G (lh_global g []) = lh_marker k N tag [] (w (lh_global g []) []) n
     ==> lh_notes k w r N J G d h (lh_const_tm g []) =
         lh_marker k N tag [] (lh_eval k w r d (lh_const_tm g [])) n`;
  lh_check "LH_READ_ENDPOINT" LH_READ_ENDPOINT
    `!k:num->A->bool w r N J G d h P g exp m cap p q fs ps ctx c u i js a t xs ds b is tag W B count.
    lh_endpoint exp m r cap p q fs ps ctx c u i js a /\
    lh_painted P g (LENGTH ctx - LENGTH ps) a t /\ lh_cut_addresses P m fs ps W B /\
    (!j. j < LENGTH fs /\ W j = B ==> count = LENGTH (lh_indices (EL j fs))) /\
    G (lh_global g []) = lh_marker k N tag [] (w (lh_global g []) []) count /\
    (!j. j < LENGTH fs ==> G (lh_global (lh_name (EL j fs)) (list_of_seq r m)) = {}) /\
    (!j. lh_admissible N (d j) (h j)) /\
    lh_follow k (lh_notes k w r N J G d h t) xs ds b is
    ==> W i = B /\ i < LENGTH fs /\ xs = [] /\ ds = [] /\ b = tag /\
        is = MAP (lh_eval k w r d) js`;
  lh_check "LH_COMPACT_STOP" LH_COMPACT_STOP
    `!k:num->A->bool w r N J G d h P g exp m cap q fs ps ctx c u i js a ts t xs ds b is tag W B count.
    oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r ctx d /\
    lh_endpoint_trace exp m r cap (lh_derives exp m r cap) q fs ps ctx c u i js a ts /\
    lh_painted P g (LENGTH ctx - LENGTH ps) a t /\ lh_cut_addresses P m fs ps W B /\
    (!j. j < LENGTH fs /\ W j = B ==> count = LENGTH (lh_indices (EL j fs))) /\
    G (lh_global g []) = lh_marker k N tag [] (w (lh_global g []) []) count /\
    (!j. j < LENGTH fs ==> G (lh_global (lh_name (EL j fs)) (list_of_seq r m)) = {}) /\
    (!j. lh_admissible N (d j) (h j)) /\
    lh_follow k (lh_notes k w r N J G d h t) xs ds b is
    ==> W i = B /\ i < LENGTH fs /\ xs = [] /\ ds = [] /\ b = tag /\
        is = MAP (lh_eval k w r (d o u)) ts`;
  lh_check "LH_PAINT_EXTEND" LH_PAINT_EXTEND
    `!k:num->A->bool w r N ps base ctx d h a x.
    lh_paint_frame k w r N ps base ctx d h /\ x IN lh_el k (lh_eval k w r d a)
    ==> lh_paint_frame k w r N ps base (lh_ext ctx a) (lh_push x d) (lh_push {} h) /\
        LENGTH (lh_ext ctx a) - LENGTH ps = SUC (LENGTH ctx - LENGTH ps)`;
  lh_check "LH_RESIDUAL_CHAIN" LH_RESIDUAL_CHAIN
    `!k:num->A->bool w exp m r cap N J G ps base P g ctx d h c.
    lh_residual_steps k w exp m r cap N J G ps base P g /\
    lh_paint_frame k w r N ps base ctx d h
    ==> !a b. RTC (\x y. lh_derives exp m r cap (lh_wh ctx x y c)) a b
         ==> !t. lh_painted P g (LENGTH ctx - LENGTH ps) a t
             ==> ?u. lh_painted P g (LENGTH ctx - LENGTH ps) b u /\
                     lh_notes k w r N J G d h t = lh_notes k w r N J G d h u`;
  lh_check "LH_CARRY_PATH" LH_CARRY_PATH
    `!k:num->A->bool w exp m r cap N J G ps base P g ctx d h a y c xs ds b is.
    lh_residual_steps k w exp m r cap N J G ps base P g /\
    lh_paint_frame k w r N ps base ctx d h /\
    lh_path (lh_derives exp m r cap) ctx a y c /\
    lh_carries k w r N J G ps P g ctx d h a xs ds b is
    ==> lh_carries k w r N J G ps P g ctx d h y xs ds b is`;
  lh_check "LH_FOLLOW_PI" LH_FOLLOW_PI
    `!k:num->A->bool w r N J G d h a c xs ds b is.
    lh_follow k (lh_notes k w r N J G d h (lh_pi_tm a c)) xs ds b is
    ==> ?x ys es. xs = CONS x ys /\ ds = CONS (lh_eval k w r d a) es /\
          x IN lh_el k (lh_eval k w r d a) /\
          lh_follow k (lh_notes k w r N J G (lh_push x d) (lh_push {} h) c) ys es b is`;
  lh_check "LH_CARRY_PI" LH_CARRY_PI
    `!k:num->A->bool w r N J G ps base P g ctx d h a c xs ds b is.
    lh_paint_frame k w r N ps base ctx d h /\
    (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_carries k w r N J G ps P g ctx d h (lh_pi_tm a c) xs ds b is
    ==> ?x ys es. xs = CONS x ys /\ ds = CONS (lh_eval k w r d a) es /\
          x IN lh_el k (lh_eval k w r d a) /\
          lh_paint_frame k w r N ps base (lh_ext ctx a) (lh_push x d) (lh_push {} h) /\
          lh_carries k w r N J G ps P g (lh_ext ctx a)
            (lh_push x d) (lh_push {} h) c ys es b is`;
  lh_check "LH_DESCENT_PATH" LH_DESCENT_PATH
    `!k:num->A->bool w exp m r cap N J G fs ps base P g W B tag count ctx d h a y c xs ds b is.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count /\
    lh_paint_frame k w r N ps base ctx d h /\
    lh_path (lh_derives exp m r cap) ctx a y c /\
    lh_carries k w r N J G ps P g ctx d h a xs ds b is
    ==> lh_carries k w r N J G ps P g ctx d h y xs ds b is /\ lh_absent [g] y`;
  lh_check "LH_DESCENT_PLAIN" LH_DESCENT_PLAIN
    `!k:num->A->bool w exp m r cap N J G fs ps base P g W B tag count ctx d h a y c xs ds b is.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count /\
    lh_paint_frame k w r N ps base ctx d h /\
    lh_path (lh_derives exp m r cap) ctx a y c /\
    lh_carries k w r N J G ps P g ctx d h a xs ds b is
    ==> ~lh_absent (MAP lh_name fs) y`;
  lh_check "LH_DESCENT_PI" LH_DESCENT_PI
    `!k:num->A->bool w exp m r cap N J G fs ps base P g W B tag count ctx d h a y c l xs ds b is.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count /\
    lh_paint_frame k w r N ps base ctx d h /\
    lh_path (lh_derives exp m r cap) ctx a (lh_pi_tm y c) l /\
    lh_carries k w r N J G ps P g ctx d h a xs ds b is
    ==> ?x ys es. xs = CONS x ys /\ ds = CONS (lh_eval k w r d y) es /\
          x IN lh_el k (lh_eval k w r d y) /\
          lh_paint_frame k w r N ps base (lh_ext ctx y) (lh_push x d) (lh_push {} h) /\
          lh_carries k w r N J G ps P g (lh_ext ctx y)
            (lh_push x d) (lh_push {} h) c ys es b is`;
  lh_check "LH_DESCENT_STOP" LH_DESCENT_STOP
    `!k:num->A->bool w exp m r cap N J G fs ps base P g W B tag count ctx d h a y l xs ds b is q c u i js ts.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count /\
    lh_paint_frame k w r N ps base ctx d h /\
    lh_path (lh_derives exp m r cap) ctx a y l /\
    lh_carries k w r N J G ps P g ctx d h a xs ds b is /\
    lh_endpoint_trace exp m r cap (lh_derives exp m r cap) q fs ps ctx c u i js y ts
    ==> W i = B /\ i < LENGTH fs /\ xs = [] /\ ds = [] /\ b = tag /\
        is = MAP (lh_eval k w r (d o u)) ts`;
  lh_check "LH_PLAIN_NO_SAMPLE" LH_PLAIN_NO_SAMPLE
    `!k:num->A->bool w exp m r cap N J G fs ps base P g W B tag count q height.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count
    ==> !bs ctx c u a d h xs ds j is.
      lh_expose exp m r cap (lh_derives exp m r cap) q fs ps height ctx c u a bs lh_plain /\
      lh_paint_frame k w r N ps base ctx d h /\
      lh_carries k w r N J G ps P g ctx d h a xs ds j is
      ==> F`;
  lh_check "LH_DESCENT_ROUTE" LH_DESCENT_ROUTE
    `!k:num->A->bool w exp m r cap N J G fs ps base P g W B tag count q height.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count
    ==> !bs ctx c u a i js ds ts d h xs cs j is.
      lh_input_trace exp m r cap (lh_derives exp m r cap) q fs ps height ctx c u a bs i js ds ts /\
      lh_paint_frame k w r N ps base ctx d h /\
      lh_carries k w r N J G ps P g ctx d h a xs cs j is
      ==> W i = B /\ i < LENGTH fs /\
          lh_input_route k (lh_eval k w r) (d o u) ds ts tag xs cs j is`;
  lh_check "LH_FIELD_ALTERNATIVES" LH_FIELD_ALTERNATIVES
    `!zs k:num->A->bool w exp m r cap q fs ps height ctx c u own js ss slots rs d ys endd
          shape n f N base notes.
    lh_paint_frame k w r N ps base ctx d notes /\ lh_walk_fields k w r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps height ctx c u own js zs ss slots rs /\
    lh_match_given k slots shape ys /\ n < LENGTH zs /\ EL n zs = lh_assume f
    ==> ?ctx' c' u' bs.
       LENGTH ctx' - LENGTH ps = n + (LENGTH ctx - LENGTH ps) /\
       lh_paint_frame k w r N ps base ctx' (lh_before_field d ys n) (ITER n (lh_push {}) notes) /\
       (lh_expose exp m r cap (lh_derives exp m r cap) q fs ps height ctx' c' u' f bs lh_plain \/
        ?i us ds ts.
          lh_branch_at k (d o u) slots shape n (lh_before_field d ys n o u') i ds ts /\
          lh_input_trace exp m r cap (lh_derives exp m r cap) q fs ps height ctx' c' u' f bs i us ds ts)`;
  lh_check "LH_FIELD_ROUTE" LH_FIELD_ROUTE
    `!zs k:num->A->bool w exp m r cap q fs ps height ctx c u own js ss slots rs d ys endd
       shape n f N base notes J G P g W B tag count xs cs b is.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count /\
    lh_paint_frame k w r N ps base ctx d notes /\ lh_walk_fields k w r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps height ctx c u own js zs ss slots rs /\
    lh_match_given k slots shape ys /\ n < LENGTH zs /\ EL n zs = lh_assume f /\
    (?t. lh_painted P g (n + (LENGTH ctx - LENGTH ps)) f t /\
      lh_follow k (lh_notes k w r N J G (lh_before_field d ys n) (ITER n (lh_push {}) notes) t) xs cs b is)
    ==> ?i z ds ts. W i = B /\ i < LENGTH fs /\
          lh_branch_at k (d o u) slots shape n z i ds ts /\
          lh_input_route k (lh_eval k w r) z ds ts tag xs cs b is /\
          (!e. lh_known e r q ==> ALL (lh_reads (lh_vocab e) r) ds /\ ALL (lh_reads (lh_vocab e) r) ts)`;
  lh_check "LH_ROUTE_PRIOR" LH_ROUTE_PRIOR
    `!k:num->A->bool w r e v z ds ts tag xs cs b is i slots shape d n l coords rows owner result witness.
    oc_sizes k /\ lh_agrees (lh_vocab e) w v /\
    ALL (lh_reads (lh_vocab e) r) ds /\ ALL (lh_reads (lh_vocab e) r) ts /\
    lh_input_route k (lh_eval k w r) z ds ts tag xs cs b is /\
    0 < l /\ lh_layout k (lh_eval k v r) l d slots /\ shape IN lh_choices k (lh_eval k v r) d slots /\
    lh_branch_at k d slots shape n z i ds ts /\
    slots = rows (lh_row_number k witness) /\ shape = SND (lh_unpair k witness)
    ==> ALL (lh_valid k) xs /\ lh_tuple k xs IN lh_samples k (lh_eval k v r) z ds /\
        b = tag /\ is = MAP (lh_eval k v r (lh_extend_tuple k z (lh_tuple k xs))) ts /\
        (i,is) IN lh_prior_inputs (lh_truth_rules k (lh_eval k v r) d coords rows owner result) witness`;
  lh_check "LH_HISTORY_SAMPLE_DESCENT" LH_HISTORY_SAMPLE_DESCENT
    `!zs k:num->A->bool w exp m r cap q fs ps height ctx c u own js ss slots rs d ys endd
       shape n f N base notes J G P g W B tag count xs cs b is e v l coords rows owner result witness.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count /\
    lh_paint_frame k w r N ps base ctx d notes /\ lh_walk_fields k w r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps height ctx c u own js zs ss slots rs /\
    lh_match_given k slots shape ys /\ n < LENGTH zs /\ EL n zs = lh_assume f /\
    (?t. lh_painted P g (n + (LENGTH ctx - LENGTH ps)) f t /\
      lh_follow k (lh_notes k w r N J G (lh_before_field d ys n) (ITER n (lh_push {}) notes) t) xs cs b is) /\
    lh_known e r q /\ lh_agrees (lh_vocab e) w v /\
    0 < l /\ lh_layout k (lh_eval k v r) l (d o u) slots /\
    shape IN lh_choices k (lh_eval k v r) (d o u) slots /\
    slots = rows (lh_row_number k witness) /\ shape = SND (lh_unpair k witness)
    ==> ?i z ds ts. W i = B /\ i < LENGTH fs /\
          lh_branch_at k (d o u) slots shape n z i ds ts /\
          ALL (lh_valid k) xs /\ lh_tuple k xs IN lh_samples k (lh_eval k v r) z ds /\
          b = tag /\ is = MAP (lh_eval k v r (lh_extend_tuple k z (lh_tuple k xs))) ts /\
          (i,is) IN lh_prior_inputs (lh_truth_rules k (lh_eval k v r) (d o u) coords rows owner result) witness`;;
