(* Audit every closed result and compare each proved statement. *)
let () =
  let results =
    [LH_RUN_TELESCOPE; LH_WALK_SEQUENCE; LH_FITS_READ; LH_WALK_FITS; LH_WALK_JOIN;
     LH_ALIGN_WALK; LH_ALIGN_BINDERS; LH_COMPLETION; LH_HEADER_VALUE; LH_COMPLETION_AT;
     LH_HEADER_FACTS; LH_HEADER_END; LH_WALK_INDEX; LH_CURRIED_HEADER; LH_ONLY_SIGS;
     LH_ONLY_STATIC; LH_ONLY_EXPORT; LH_SIGS_LIVE; LH_SIGS_KEY; LH_SET_HEADERS;
     LH_FRESH_HEADER_AT; LH_SET_OLD; LH_SET_AT; LH_REALIZE_HEADERS; LH_EXPANDED_CODE;
     LH_EXPANDED_CLASS; LH_EXPANDED_TABLE; LH_EXPANDED_LIVE; LH_LIVE_AGREE; LH_WALK_AGREE;
     LH_PARAMS_AGREE; LH_INDEX_RETURN; LH_FULL_PARAMS; LH_FULL_PUSH; LH_FULL_TUPLE;
     LH_COMPLETES; LH_COMPLETE_INPUT; LH_LINKS; LH_LINKS_TAIL; LH_WIRE_ALIGNED;
     LH_BLOCK_CONTEXT; LH_BLOCK_PARAMETERS; LH_BLOCK_WIRES; LH_ROW_REALIZED; LH_EXPANDED_ROW;
     LH_SLOT_READS; LH_DOMAIN_READS; LH_ARGUMENT_READS; LH_ENDPOINT_READS; LH_INPUT_READS;
     LH_TRACE_READS; LH_REBASE_ARGS; LH_REBASE_INPUTS; LH_REBASE_SLOTS; LH_DIRECT_ROW;
     LH_BLOCK_CORRESPONDENCE] in
  if List.length results <> 56 || List.length (List.sort_uniq compare results) <> 56
  then failwith "Stage 14 headers inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 headers result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_RUN_TELESCOPE" LH_RUN_TELESCOPE
    `!es k:num->A->bool w e m r cap g f z j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es /\
    (!d. lh_fits k w r (APPEND g es) d ==>
         lh_eval k w r d z IN lh_class k j /\ f d IN lh_el k (lh_eval k w r d z))
    ==> !d xs u. lh_fits k w r g d /\ lh_walk_fields k w r d es xs u
      ==> lh_run_args k (lh_curry_telescope k w r d es f) xs = f u`;
  lh_check "LH_WALK_SEQUENCE" LH_WALK_SEQUENCE
    `!zs k:num->A->bool w r d ys u. lh_walk_fields k w r d zs ys u ==>
      REVERSE (list_of_seq u (LENGTH zs)) = ys /\
      lh_index_spine k (lh_eval k w r) d zs ys`;
  lh_check "LH_FITS_READ" LH_FITS_READ
    `!zs k:num->A->bool w r g u. lh_binders zs /\ lh_fits k w r (APPEND g zs) u ==>
     ?d ys. lh_fits k w r g d /\ lh_walk_fields k w r d zs ys u`;
  lh_check "LH_WALK_FITS" LH_WALK_FITS
    `!zs k:num->A->bool w r g d ys u. lh_fits k w r g d /\ lh_walk_fields k w r d zs ys u
   ==> lh_fits k w r (APPEND g zs) u`;
  lh_check "LH_WALK_JOIN" LH_WALK_JOIN
    `!xs k:num->A->bool w r d ys u zs ts v.
   lh_walk_fields k w r d xs ys u /\ lh_walk_fields k w r u zs ts v ==>
   lh_walk_fields k w r d (APPEND xs zs) (APPEND ys ts) v`;
  lh_check "LH_ALIGN_WALK" LH_ALIGN_WALK
    `!xs k:num->A->bool w e m r cap g ys d zs u.
   oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
   lh_align r cap (lh_derives e m r cap) g xs ys ==>
   (lh_walk_fields k w r d xs zs u <=> lh_walk_fields k w r d ys zs u)`;
  lh_check "LH_ALIGN_BINDERS" LH_ALIGN_BINDERS
    `!xs r cap p g ys. lh_align r cap p g xs ys ==> lh_binders ys`;
  lh_check "LH_COMPLETION_AT" LH_COMPLETION_AT
    `!k:num->A->bool w r fs i d ys u f.
    lh_walk_fields k w r d (lh_indices (EL i fs)) ys u
    ==> lh_completion fs i f u = f d (i,ys)`;
  lh_check "LH_HEADER_FACTS" LH_HEADER_FACTS
    `!e m r cap fs ps h i. lh_check_families e m r cap fs ps h /\ i < LENGTH fs
   ==> let a = EL i fs in
       lh_align r cap (lh_derives e m r cap) [] ps (lh_pars a) /\
       lh_binders (lh_pars a) /\ lh_binders (lh_indices a) /\
       lh_n2 e m r cap [] (APPEND (lh_pars a) (lh_indices a)) /\
       lh_leval r (lh_height a) = lh_leval r h`;
  lh_check "LH_HEADER_END" LH_HEADER_END
    `!k:num->A->bool w e m r cap fs ps h i f.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_check_families e m r cap fs ps h /\
    i < LENGTH fs /\
    (!d q. lh_fits k w r ps d /\ lh_index_domain k w r d fs q ==>
           f d q IN lh_class k (lh_leval r h))
    ==> !u. lh_fits k w r (APPEND (lh_pars (EL i fs)) (lh_indices (EL i fs))) u ==>
        lh_completion fs i f u IN lh_class k (lh_leval r h)`;
  lh_check "LH_WALK_INDEX" LH_WALK_INDEX
    `!es k:num->A->bool w r d ys. lh_index_spine k (lh_eval k w r) d es ys ==>
    ?u. lh_walk_fields k w r d es ys u`;
  lh_check "LH_CURRIED_HEADER" LH_CURRIED_HEADER
    `!k:num->A->bool w e m r cap fs ps h i f.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_check_families e m r cap fs ps h /\
    i < LENGTH fs /\
    (!d q. lh_fits k w r ps d /\ lh_index_domain k w r d fs q ==>
           f d q IN lh_class k (lh_leval r h))
    ==> lh_header_value k w r fs i f IN
            lh_el k (lh_eval k w r (\j. lh_star k) (lh_header (EL i fs))) /\
        (!xs d ys. lh_walk_fields k w r (\j. lh_star k) ps xs d /\
           lh_index_domain k w r d fs (i,ys) ==>
           lh_run_args k (lh_header_value k w r fs i f) (APPEND xs ys) = f d (i,ys))`;
  lh_check "LH_ONLY_STATIC" LH_ONLY_STATIC
    `!e items r. lh_only_sigs e items ==> lh_static e (APPEND e (lh_permit r items))`;
  lh_check "LH_ONLY_EXPORT" LH_ONLY_EXPORT
    `!e items r j. lh_only_sigs e items /\ lh_bound_names e /\
    (!c n a m b. MEM (lh_sig c n a) items /\ MEM (lh_sig c m b) items ==> n = m) /\
    lh_export (APPEND e (lh_permit r items)) j /\ ~lh_export e j
    ==> ?c n a. MEM (lh_sig c n a) items /\ j = lh_value_req c (list_of_seq r n) a`;
  lh_check "LH_SIGS_LIVE" LH_SIGS_LIVE
    `!k:num->A->bool w v e items r.
   lh_live k e w /\ lh_indexed e /\ lh_only_sigs e items /\
   (!c n a m b. MEM (lh_sig c n a) items /\ MEM (lh_sig c m b) items ==> n = m) /\
   lh_prepared (APPEND e (lh_permit r items)) /\ lh_agrees (lh_vocab e) w v /\
   (!c n a s. MEM (lh_sig c n a) items ==> lh_meets k v s (lh_value_req c (list_of_seq r n) a))
   ==> lh_live k (APPEND e (lh_permit r items)) v`;
  lh_check "LH_SIGS_KEY" LH_SIGS_KEY
    `!k:num->A->bool w v e m r cap t c s. lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_form r cap (lh_derives e m r cap) [] t /\
    v (lh_global c (list_of_seq r m)) [] IN lh_el k (lh_eval k w r (\j. lh_star k) t)
    ==> lh_meets k v s (lh_value_req c (list_of_seq r m) t)`;
  lh_check "LH_FRESH_HEADER_AT" LH_FRESH_HEADER_AT
    `!e fs i. lh_fresh e (lh_names fs) /\ i < LENGTH fs ==> lh_fresh e [lh_name (EL i fs)]`;
  lh_check "LH_SET_OLD" LH_SET_OLD
    `!k:num->A->bool w r m fs f e.
    lh_prepared e /\ lh_fresh e (lh_names fs) ==>
    lh_agrees (lh_vocab e) w (lh_set_headers k w r m fs f)`;
  lh_check "LH_SET_AT" LH_SET_AT
    `!k:num->A->bool w r m fs f e i.
   lh_fresh e (lh_names fs) /\ i < LENGTH fs ==>
   lh_set_headers k w r m fs f (lh_global (lh_name (EL i fs)) (list_of_seq r m)) [] =
      lh_header_value k w r fs i f`;
  lh_check "LH_REALIZE_HEADERS" LH_REALIZE_HEADERS
    `!k:num->A->bool w e m r cap fs ps h f.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_check_families e m r cap fs ps h /\
    (!d q. lh_fits k w r ps d /\ lh_index_domain k w r d fs q ==>
           f d q IN lh_class k (lh_leval r h))
    ==> let v = lh_set_headers k w r m fs f in
      lh_agrees (lh_vocab e) w v /\ lh_live k (APPEND e (lh_permit r (lh_headers m fs))) v /\
      (!i xs d ys. i < LENGTH fs /\ lh_walk_fields k w r (\j. lh_star k) ps xs d /\
        lh_index_domain k w r d fs (i,ys) ==>
        lh_run_args k (v (lh_global (lh_name (EL i fs)) (list_of_seq r m)) [])
                      (APPEND xs ys) = f d (i,ys))`;
  lh_check "LH_EXPANDED_CLASS" LH_EXPANDED_CLASS
    `!k:num->A->bool w e m r cap wide ps h vs d q.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e (APPEND e (lh_permit r (lh_headers m wide))) m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs
    ==> lh_expanded_code k w e m r cap wide ps h vs d q IN lh_class k (lh_leval r h)`;
  lh_check "LH_EXPANDED_LIVE" LH_EXPANDED_LIVE
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_expanded_table k w e m r cap wide ps h vs in
        let f = lh_expanded_code k w e m r cap wide ps h vs in
        lh_agrees (lh_vocab e) w v /\ lh_live k (APPEND e (lh_permit r (lh_headers m wide))) v /\
        (!i xs d ys. i < LENGTH wide /\ lh_walk_fields k w r (\j. lh_star k) ps xs d /\
          lh_index_domain k w r d wide (i,ys) ==>
          lh_run_args k (v (lh_global (lh_name (EL i wide)) (list_of_seq r m)) [])
                        (APPEND xs ys) = f d (i,ys))`;
  lh_check "LH_LIVE_AGREE" LH_LIVE_AGREE
    `!k:num->A->bool w e v. lh_live k e w /\ lh_agrees (lh_vocab e) w v ==> lh_live k e v`;
  lh_check "LH_WALK_AGREE" LH_WALK_AGREE
    `!zs k:num->A->bool w e v m r cap g d ys u.
    lh_prepared e /\ lh_agrees (lh_vocab e) w v /\ lh_derives e m r cap (lh_ctx (APPEND g zs)) /\
    lh_walk_fields k w r d zs ys u ==> lh_walk_fields k v r d zs ys u`;
  lh_check "LH_PARAMS_AGREE" LH_PARAMS_AGREE
    `!k:num->A->bool w e v m r cap ps xs d.
    lh_prepared e /\ lh_agrees (lh_vocab e) w v /\ lh_derives e m r cap (lh_ctx ps) /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d
    ==> lh_fits k v r ps d /\ MAP (lh_eval k v r d) (lh_vars (LENGTH ps) 0) = xs`;
  lh_check "LH_INDEX_RETURN" LH_INDEX_RETURN
    `!k:num->A->bool w e v m r cap fs ps h d q.
    lh_prepared e /\ lh_agrees (lh_vocab e) w v /\ lh_check_families e m r cap fs ps h /\
    lh_index_domain k v r d fs q ==> lh_index_domain k w r d fs q`;
  lh_check "LH_FULL_PUSH" LH_FULL_PUSH
    `!ps base:num->A n u x. lh_full_params ps base n u ==>
    lh_full_params ps base (SUC n) (lh_push x u)`;
  lh_check "LH_FULL_TUPLE" LH_FULL_TUPLE
    `!xs k:num->A->bool ps base n u. oc_sizes k /\ lh_full_params ps base n u /\
   ALL (lh_valid k) xs ==> lh_full_params ps base (n + LENGTH xs) (lh_extend_tuple k u (lh_tuple k xs))`;
  lh_check "LH_COMPLETE_INPUT" LH_COMPLETE_INPUT
    `!k:num->A->bool v e exp m r cap fs ps h g c u a bs i js ds ts d base n z code p.
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k v r c d /\ lh_track_params ps base c d /\ lh_full_params ps base n z /\
    lh_completes k v r m fs ps base code /\
    lh_input_trace exp m r cap p (lh_derives e m r cap) fs ps h g c u a bs i js ds ts
    ==> !xs. ALL (lh_valid k) xs /\ lh_tuple k xs IN lh_samples k (lh_eval k v r) d ds ==>
       code (lh_index_at (lh_eval k v r) (lh_extend_tuple k d (lh_tuple k xs)) i ts) =
       lh_header_at k v r m fs ps (n + LENGTH xs) i
           (lh_extend_tuple k z (lh_tuple k xs)) (lh_extend_tuple k d (lh_tuple k xs)) ts`;
  lh_check "LH_LINKS_TAIL" LH_LINKS_TAIL
    `!k:num->A->bool v d i ds ts tail j x b code.
    oc_sizes k /\ lh_wired k v d tail (SUC j) x b /\
    lh_links k v d (CONS (lh_branch i ds ts) tail) j x b code
    ==> lh_links k v d tail (SUC j) x b code /\
        (!xs. ALL (lh_valid k) xs /\ lh_tuple k xs IN lh_samples k v d ds ==>
          b (lh_pair k (lh_nat k j) (lh_tuple k xs)) =
          code (lh_index_at v (lh_extend_tuple k d (lh_tuple k xs)) i ts))`;
  lh_check "LH_WIRE_ALIGNED" LH_WIRE_ALIGNED
    `!zs k:num->A->bool v e exp m r cap p fs ps h g c u i js ss slots ts d base n z j x b code.
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k v r c d /\ lh_track_params ps base c d /\ lh_full_params ps base n z /\
    lh_completes k v r m fs ps base code /\
    lh_field_trace exp m r cap p (lh_derives e m r cap) fs ps h g c u i js zs ss slots ts /\
    lh_wired k (lh_eval k v r) d slots j x b /\
    lh_links k (lh_eval k v r) d slots j x b code
    ==> lh_aligned k v r m fs ps n z d slots j x b`;
  lh_check "LH_BLOCK_CONTEXT" LH_BLOCK_CONTEXT
    `!e m r cap fs ks hits wide vs packs out.
    lh_install e m r cap fs ks hits wide vs packs out ==>
    lh_derives e m r cap (lh_ctx (lh_pars (HD fs)))`;
  lh_check "LH_BLOCK_PARAMETERS" LH_BLOCK_PARAMETERS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out xs d.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_walk_fields k w r (\j. lh_star k) (lh_pars (HD fs)) xs d
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_expanded_table k w e m r cap wide ps h vs in
        let f = lh_expanded_code k w e m r cap wide ps h vs in
        lh_realization k v e m r cap /\
        lh_realization k v (APPEND e (lh_permit r (lh_headers m wide))) m r cap /\
        lh_fits k v r ps d /\ lh_completes k v r m wide ps d (f d) /\
        (!q. f d q IN lh_class k (lh_leval r h))`;
  lh_check "LH_BLOCK_WIRES" LH_BLOCK_WIRES
    `!zs k:num->A->bool v e exp m r cap fs ps h g u i js ss slots ts d x code.
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m fs ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
        fs ps h g ps u i js zs ss slots ts /\
    x IN lh_choices k (lh_eval k v r) d slots
    ==> let b = code o lh_port_target k (lh_eval k v r) d slots 0 x in
        lh_wired k (lh_eval k v r) d slots 0 x b /\
        lh_aligned k v r m fs ps (LENGTH ps) d d slots 0 x b`;
  lh_check "LH_ROW_REALIZED" LH_ROW_REALIZED
    `!zs k:num->A->bool v e exp m r cap fs ps h i js ss slots ts d x code.
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap fs ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m fs ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
        fs ps h ps ps I i js zs ss slots ts /\
    x IN lh_choices k (lh_eval k v r) d slots
    ==> let b = code o lh_port_target k (lh_eval k v r) d slots 0 x in
        lh_wired k (lh_eval k v r) d slots 0 x b /\
        (!ys. lh_actual_fields k (lh_eval k v r) d slots 0 x b ys <=>
        lh_match_given k slots x ys /\ ?u. lh_walk_fields k v r d zs ys u)`;
  lh_check "LH_EXPANDED_ROW" LH_EXPANDED_ROW
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out xs d z.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_walk_fields k w r (\j. lh_star k) (lh_pars (HD fs)) xs d /\ z IN lh_row_range vs
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_expanded_table k w e m r cap wide ps h vs in
        let code = lh_expanded_code k w e m r cap wide ps h vs d in
        let exp = APPEND e (lh_permit r (lh_headers m wide)) in
        let pick = lh_pick_row e exp m r cap wide ps h vs in
        let slots = FST (lh_at_row vs pick z) and ev = lh_eval k v r in
        let fields = lh_fields (EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide))) in
        !x. x IN lh_choices k ev d slots ==>
          let b = code o lh_port_target k ev d slots 0 x in
          lh_wired k ev d slots 0 x b /\
          (!ys. lh_actual_fields k ev d slots 0 x b ys <=>
             lh_match_given k slots x ys /\ ?u. lh_walk_fields k v r d fields ys u)`;
  lh_check "LH_DOMAIN_READS" LH_DOMAIN_READS
    `!p e q r cap h g c u a b.
   lh_known e r q /\ lh_compact_domain p q r cap h g c u a b
   ==> lh_reads (lh_vocab e) r b`;
  lh_check "LH_ARGUMENT_READS" LH_ARGUMENT_READS
    `!es e r p q g c u xs ys js ts.
   lh_known e r q /\ lh_arg_trace p q g c u xs ys es js ts
   ==> ALL (lh_reads (lh_vocab e) r) ts`;
  lh_check "LH_ENDPOINT_READS" LH_ENDPOINT_READS
    `!e exp m r cap p q fs ps g c u i js a ts.
    lh_known e r q /\ lh_endpoint_trace exp m r cap p q fs ps g c u i js a ts
    ==> ALL (lh_reads (lh_vocab e) r) ts`;
  lh_check "LH_INPUT_READS" LH_INPUT_READS
    `!bs e exp m r cap p q fs ps h g c u a i js ds ts.
    lh_known e r q /\ lh_input_trace exp m r cap p q fs ps h g c u a bs i js ds ts
    ==> ALL (lh_reads (lh_vocab e) r) ds /\ ALL (lh_reads (lh_vocab e) r) ts`;
  lh_check "LH_TRACE_READS" LH_TRACE_READS
    `!zs e exp m r cap p q fs ps h g c u i js ss slots ts.
    lh_known e r q /\ lh_field_trace exp m r cap p q fs ps h g c u i js zs ss slots ts
    ==> ALL (lh_slot_reads (lh_vocab e) r) slots /\ ALL (lh_reads (lh_vocab e) r) ts`;
  lh_check "LH_REBASE_ARGS" LH_REBASE_ARGS
    `!ts s r k:num->A->bool w v. lh_agrees s w v /\ ALL (lh_reads s r) ts ==>
    !d i. lh_index_at (lh_eval k w r) d i ts = lh_index_at (lh_eval k v r) d i ts`;
  lh_check "LH_REBASE_INPUTS" LH_REBASE_INPUTS
    `!ds s r k:num->A->bool w v. lh_agrees s w v /\ ALL (lh_reads s r) ds ==>
     !d b. lh_samples k (lh_eval k w r) d ds = lh_samples k (lh_eval k v r) d ds /\
           lh_input_product k (lh_eval k w r) d ds b = lh_input_product k (lh_eval k v r) d ds b /\
           lh_curry_inputs k (lh_eval k w r) d ds b = lh_curry_inputs k (lh_eval k v r) d ds b /\
           (lh_input_types k (lh_eval k w r) d ds b <=> lh_input_types k (lh_eval k v r) d ds b)`;
  lh_check "LH_REBASE_SLOTS" LH_REBASE_SLOTS
    `!slots s r k:num->A->bool w v. lh_agrees s w v /\ ALL (lh_slot_reads s r) slots ==>
    !d j x y b ys.
      lh_choices k (lh_eval k w r) d slots = lh_choices k (lh_eval k v r) d slots /\
      lh_ports k (lh_eval k w r) d slots j x = lh_ports k (lh_eval k v r) d slots j x /\
      lh_port_target k (lh_eval k w r) d slots j x y = lh_port_target k (lh_eval k v r) d slots j x y /\
      (lh_wired k (lh_eval k w r) d slots j x b <=> lh_wired k (lh_eval k v r) d slots j x b) /\
      (lh_actual_fields k (lh_eval k w r) d slots j x b ys <=>
       lh_actual_fields k (lh_eval k v r) d slots j x b ys)`;
  lh_check "LH_DIRECT_ROW" LH_DIRECT_ROW
    `!zs k:num->A->bool w v e exp m r cap fs ps h i js ss slots ts d code.
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap fs ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m fs ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
        fs ps h ps ps I i js zs ss slots ts
    ==> (!x. x IN lh_choices k (lh_eval k w r) d slots ==>
         let b = code o lh_port_target k (lh_eval k w r) d slots 0 x in
         lh_wired k (lh_eval k w r) d slots 0 x b /\
         (!ys. lh_actual_fields k (lh_eval k w r) d slots 0 x b ys <=>
          lh_match_given k slots x ys /\ ?u. lh_walk_fields k v r d zs ys u)) /\
        (!ys u. lh_walk_fields k v r d zs ys u ==>
          lh_index_at (lh_eval k v r) u i js =
          lh_index_at (lh_eval k w r) (lh_extend_tuple k d (lh_field_tuple k slots ys)) i ts)`;
  lh_check "LH_BLOCK_CORRESPONDENCE" LH_BLOCK_CORRESPONDENCE
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out xs d z.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_walk_fields k w r (\j. lh_star k) (lh_pars (HD fs)) xs d /\ z IN lh_row_range vs
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_expanded_table k w e m r cap wide ps h vs in
        let code = lh_expanded_code k w e m r cap wide ps h vs d in
        let exp = APPEND e (lh_permit r (lh_headers m wide)) in
        let pick = lh_pick_row e exp m r cap wide ps h vs in
        let slots = FST (lh_at_row vs pick z) and ev = lh_eval k w r in
        let fields = lh_fields (EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide))) in
        (!x. x IN lh_choices k ev d slots ==>
          let b = code o lh_port_target k ev d slots 0 x in
          lh_wired k ev d slots 0 x b /\
          (!ys. lh_actual_fields k ev d slots 0 x b ys <=>
             lh_match_given k slots x ys /\ ?u. lh_walk_fields k v r d fields ys u)) /\
        (!ys u. lh_walk_fields k v r d fields ys u ==>
           lh_index_at (lh_eval k v r) u (lh_row_index vs z) (lh_results (lh_row_ctor vs z)) =
           lh_index_at ev (lh_extend_tuple k d (lh_field_tuple k slots ys))
             (lh_row_index vs z) (SND (lh_at_row vs pick z)))`;;
