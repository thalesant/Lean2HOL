(* Every theorem returned by the stage, including datatype packages. *)
let () =
  let results =
    [LH_PATHS; LH_FOREST; LH_ADDRESS_BOUND; LH_FOREST_BOUND; LH_GRAFT; LH_GRAFT_CLAUSES;
     LH_GRAFT_EQ; LH_GRAFT_CONG; LH_GRAFT_IN; LH_LABELLED; LH_WITNESS; LH_TREE_METHODS;
     LH_WITNESS_EXISTS; LH_WITNESS_IN; LH_WITNESS_CASES; LH_WITNESS_UNIQUE; LH_TREE_READ;
     LH_TREE_READBACK; LH_FIBER; LH_TREE_IMAGE; LH_STAGE_CLOSED; LH_GENERATED_STAGE;
     LH_TREE_BOUND; LH_SHAPE_RULES; LH_SHAPE_BOUNDS; LH_SHAPE_BOUND; LH_FIBER_PACK;
     LH_UNPAIR; LH_UNPAIR_PAIR; LH_ATOM_VIEW; LH_SHADE; LH_SHADE_ATOM; LH_SHADE_POINTS;
     LH_SHADE_IND; LH_SHADE_QUO; LH_SHADE_PI; LH_PROFILE_ENTRY; LH_IND_SHADE_SMALL;
     LH_QUO_SHADE_SMALL; LH_DATA_SHADE; LH_VISIBLE; LH_VISIBLE_SIZE; LH_VISIBLE_CASES;
     LH_SHADE_SMALL;
     LH_ARG_TRACE; LH_ARG_RECOVER; LH_ENDPOINT_TRACE; LH_ENDPOINT_RECOVER; LH_INPUT_TRACE;
     LH_INPUT_RECOVER; LH_SLOT_INDUCT; LH_SLOT_RECURSION; LH_FIELD_TRACE; LH_FIELD_RECOVER;
     LH_BOUNDED; LH_SLOT_CASE; LH_LAYOUT; LH_U4_VISIBLE; LH_U4_PUSH; LH_INPUT_BOUNDS;
     LH_FIELD_BOUNDS; LH_U4_RECOVER; LH_SAMPLES; LH_NO_SAMPLE; LH_ONE_TUPLE; LH_SAMPLES_SMALL;
     LH_CHOICES; LH_PORTS; LH_CHOICES_SMALL; LH_PORTS_SMALL; LH_ROW_NUMBER; LH_NUMBERED_PAIR;
     LH_SHAPE_SET; LH_SHAPE_PORTS; LH_SHAPE_SET_SMALL; LH_INDEX_AT; LH_EXTEND_TUPLE;
     LH_EXTEND_TUPLE_CONS; LH_SHAPE_INDEX; LH_PORT_TARGET; LH_SHAPE_TARGET; LH_BRANCH_TARGET;
     LH_DIRECT_PORT; LH_EMPTY_PORTS; LH_COMPACT_RULES; LH_COMPACT_BOUND; LH_INDEX_SPINE;
     LH_OPEN_ENV; LH_ARG_SOUND; LH_BLOCK_LAYOUT;
     LH_ALONG; LH_ALONG_MONO; LH_BRANCH_PI; LH_PREVIEW; LH_GRAPH_STAGE; LH_PREVIEW_SMALL;
     LH_PI_POSITIVE; LH_BRANCH_STATUS; LH_BRANCH_PROPER; LH_PREVIEW_READBACK;
     LH_RETAIN; LH_SEED; LH_ALONG_ALL; LH_FIRST_VIEW; LH_PRESENTS; LH_FAMILY_STAGE;
     LH_RETAIN_STAGE; LH_SEED_STAGE; LH_FIRST_STAGE; LH_LAYERS; LH_LEVEL_VIEW;
     LH_LAYERS_STABLE; LH_PREVIEW_AGREE; LH_FIRST_AGREE; LH_VIEW_STEP; LH_LAYERS_STAGE;
     LH_LEVEL_STAGE; LH_SERIES; LH_SERIES_PACK; LH_SEQUENCE; LH_SEQUENCE_PACK; LH_SHOWS;
     LH_SHOWS_READ; LH_SEQUENCE_SHOWS; LH_FIRST_READBACK; LH_NO_SELF_NODE;
     LH_MARKED_DATA; LH_MARKED_READ; LH_MARKED_EQUAL; LH_MARKED_SHARED; LH_LIST_PROFILE;
     LH_LIST_OBSERVATION; LH_LIST_DISTINCT; LH_LIST_LIFT; LH_NESTED_LISTS;
     LH_UNUSED_PARAMETER; LH_TWO_INPUTS_BLOCKED; LH_RETAIN_EQ;
     LH_STAIRS; LH_STAIR_ROWS; LH_STAIR_LABELLED; LH_STAIR_SEED; LH_STAIR_ROOT;
     LH_STAIR_SMALL; LH_STAIR_TREE; LH_STAIR_CASES; LH_STAIR_HEIGHT; LH_UNBOUNDED_TREE] in
  if List.length results <> 148 || List.length (List.sort_uniq compare results) <> 148
  then failwith "Stage 8 inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 8 result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ADDRESS_BOUND" LH_ADDRESS_BOUND
    `!k:num->A->bool h d s.
        oc_sizes k /\ lh_small k h d /\ lh_small k h s
        ==> lh_paths d CROSS s <=_c lh_product k (lh_sequences k d) s`;
  lh_check "LH_FOREST_BOUND" LH_FOREST_BOUND
    `!k:num->A->bool h d s.
        oc_sizes k /\ lh_small k h d /\ lh_small k h s
        ==> lh_forest d s <_c k h`;
  lh_check "LH_GRAFT_CLAUSES" LH_GRAFT_CLAUSES
    `!s:A b r a x xs.
        (([],a) IN lh_graft s b r <=> a = s) /\
        ((CONS x xs,a) IN lh_graft s b r <=> x IN b /\ (xs,a) IN r x)`;
  lh_check "LH_GRAFT_EQ" LH_GRAFT_EQ
    `!s:A b r t c u.
        lh_graft s b r = lh_graft t c u
        ==> s = t /\ (!x. x IN b /\ x IN c ==> r x = u x)`;
  lh_check "LH_GRAFT_CONG" LH_GRAFT_CONG
    `!s:A b r u. (!x. x IN b ==> r x = u x)
        ==> lh_graft s b r = lh_graft s b u`;
  lh_check "LH_GRAFT_IN" LH_GRAFT_IN
    `!d:A->bool s a b r.
        a IN s /\ b SUBSET d /\ (!x. x IN b ==> r x IN lh_forest d s)
        ==> lh_graft a b r IN lh_forest d s`;
  lh_check "LH_TREE_METHODS" LH_TREE_METHODS
    `!r:(I,A,A,W)lh_system l d s.
        lh_labelled r l d s ==>
        lh_methods r (\q. lh_forest d s) (\w. lh_graft (l w) (lh_positions r w))`;
  lh_check "LH_WITNESS_EXISTS" LH_WITNESS_EXISTS
    `!r:(I,A,A,W)lh_system l d s q.
        lh_labelled r l d s /\ q IN lh_generated r ==> ?t. (q,t) IN lh_witness r l d s`;
  lh_check "LH_WITNESS_IN" LH_WITNESS_IN
    `!r:(I,A,A,W)lh_system l d s q t.
        lh_labelled r l d s /\ (q,t) IN lh_witness r l d s
        ==> q IN lh_generated r /\ t IN lh_forest d s`;
  lh_check "LH_WITNESS_CASES" LH_WITNESS_CASES
    `!r:(I,A,A,W)lh_system l d s q t.
        (q,t) IN lh_witness r l d s ==>
        ?w a. lh_enabled r w /\
              (!x. x IN lh_positions r w ==> (lh_input_at r w x,a x) IN lh_witness r l d s) /\
              q = lh_out r w /\ t = lh_graft (l w) (lh_positions r w) a`;
  lh_check "LH_WITNESS_UNIQUE" LH_WITNESS_UNIQUE
    `!r:(I,A,A,W)lh_system l d s.
        lh_labelled r l d s ==>
        !q t. (q,t) IN lh_witness r l d s ==>
              !p. (p,t) IN lh_witness r l d s ==> q = p`;
  lh_check "LH_TREE_READBACK" LH_TREE_READBACK
    `!r:(I,A,A,W)lh_system l d s q t.
        lh_labelled r l d s /\ (q,t) IN lh_witness r l d s
        ==> lh_tree_read r l d s t = q`;
  lh_check "LH_TREE_IMAGE" LH_TREE_IMAGE
    `!r:(I,A,A,W)lh_system l d s i.
        lh_labelled r l d s ==>
        lh_fiber r i = IMAGE (SND o lh_tree_read r l d s)
          {t | ?v. ((i,v),t) IN lh_witness r l d s}`;
  lh_check "LH_GENERATED_STAGE" LH_GENERATED_STAGE
    `!k:num->A->bool h r:(I,A,A,W)lh_system.
        lh_stage_closed k h r ==> !q. q IN lh_generated r ==> SND q IN lh_stage k h`;
  lh_check "LH_TREE_BOUND" LH_TREE_BOUND
    `!k:num->A->bool h r:(I,A,A,W)lh_system l d s i.
        oc_sizes k /\ lh_small k h d /\ lh_small k h s /\
        lh_labelled r l d s /\ lh_stage_closed k h r
        ==> lh_small k h (lh_fiber r i)`;
  lh_check "LH_SHAPE_BOUND" LH_SHAPE_BOUND
    `!k:num->A->bool h s b i:A->I j n u.
        oc_sizes k /\ lh_shape_bounds k h s b n
        ==> lh_small k h (lh_fiber (lh_shape_rules s b i j n) u)`;
  lh_check "LH_FIBER_PACK" LH_FIBER_PACK
    `!k:num->A->bool h s b i:A->I j n u.
        oc_sizes k /\ lh_shape_bounds k h s b n
        ==> lh_code k (lh_fiber (lh_shape_rules s b i j n) u) IN lh_stage k h /\
            lh_elts k (lh_code k (lh_fiber (lh_shape_rules s b i j n) u)) =
              lh_fiber (lh_shape_rules s b i j n) u`;
  lh_check "LH_UNPAIR_PAIR" LH_UNPAIR_PAIR
    `!k:num->A->bool x y. oc_sizes k /\ lh_valid k x /\ lh_valid k y
        ==> lh_unpair k (lh_pair k x y) = (x,y)`;
  lh_check "LH_SHADE_ATOM" LH_SHADE_ATOM
    `!k:num->A->bool n z.
        ~(lh_label k z = 5) ==> lh_shade k n z = lh_atom_view k n z`;
  lh_check "LH_SHADE_POINTS" LH_SHADE_POINTS
    `!k:num->A->bool n. oc_sizes k ==>
       lh_shade k n (lh_bot k) = lh_bot k /\ lh_shade k n (lh_top k) = lh_top k /\
       (!i. lh_shade k n (lh_sort k i) = lh_sort k i)`;
  lh_check "LH_SHADE_IND" LH_SHADE_IND
    `!k:num->A->bool n i r p d s.
        oc_sizes k /\ lh_valid k r /\ lh_valid k p /\ lh_valid k d /\ lh_valid k s
        ==> lh_shade k n (lh_ty k i (lh_tag k 9 [r;p]) d s) =
            lh_tag k 12 [r;lh_get k p (lh_nat k n)]`;
  lh_check "LH_SHADE_QUO" LH_SHADE_QUO
    `!k:num->A->bool n i a r s.
        oc_sizes k /\ lh_valid k a /\ lh_valid k r /\ lh_valid k s
        ==> lh_shade k n (lh_ty k i (lh_tag k 10 []) (lh_pair k a r) s) =
            lh_tag k 11 [lh_nat k i;a;r]`;
  lh_check "LH_SHADE_PI" LH_SHADE_PI
    `!k:num->A->bool a b.
        oc_sizes k /\ lh_proper k a b ==>
        lh_shade k 0 (lh_pi k a b) = lh_tag k 13 [a] /\
        (!n. lh_shade k (SUC n) (lh_pi k a b) =
             lh_tag k 14 [a;lh_graph k (lh_el k a) (\x. lh_shade k n (b x))])`;
  lh_check "LH_PROFILE_ENTRY" LH_PROFILE_ENTRY
    `!k:num->A->bool i p n.
        oc_sizes k /\ 0 < i /\ lh_profile k i p
        ==> lh_get k p (lh_nat k n) IN lh_stage k i`;
  lh_check "LH_IND_SHADE_SMALL" LH_IND_SHADE_SMALL
    `!k:num->A->bool i r p d s n.
        oc_sizes k /\ 0 < i /\ lh_profile k i p /\ lh_ind_carrier k r p s /\
        lh_tag k 9 [r;p] IN lh_stage k i /\ d IN lh_stage k i /\ s IN lh_stage k i
        ==> lh_shade k n (lh_ty k i (lh_tag k 9 [r;p]) d s) IN lh_stage k i`;
  lh_check "LH_QUO_SHADE_SMALL" LH_QUO_SHADE_SMALL
    `!k:num->A->bool i a r s n.
        oc_sizes k /\ 0 < i /\ lh_quo_carrier k i a r s /\
        lh_pair k a r IN lh_stage k i /\ s IN lh_stage k i
        ==> lh_shade k n (lh_ty k i (lh_tag k 10 []) (lh_pair k a r) s) IN lh_stage k i`;
  lh_check "LH_DATA_SHADE" LH_DATA_SHADE
    `!k:num->A->bool i b d s n.
        oc_sizes k /\ 0 < i /\ lh_data k i b d s
        ==> lh_shade k n (lh_ty k i b d s) IN lh_stage k i`;
  lh_check "LH_VISIBLE_SIZE" LH_VISIBLE_SIZE
    `!k:num->A->bool h a. oc_sizes k /\ 0 < h /\ lh_visible k h a
        ==> a IN lh_stage k h /\ lh_small k h (lh_el k a)`;
  lh_check "LH_VISIBLE_CASES" LH_VISIBLE_CASES
    `!k:num->A->bool h z.
       oc_sizes k /\ lh_visible k h z ==>
       z = lh_bot k \/ z = lh_top k \/ (?i. z = lh_sort k i) \/
       (?i b d s. 0 < i /\ i <= h /\ lh_data k i b d s /\ z = lh_ty k i b d s) \/
       (?a b. lh_proper k a b /\ lh_visible k h a /\
              (!x. x IN lh_el k a ==> lh_visible k h (b x)) /\ z = lh_pi k a b)`;
  lh_check "LH_SHADE_SMALL" LH_SHADE_SMALL
    `!k:num->A->bool h. oc_sizes k /\ 0 < h ==>
       !n z. lh_visible k h z ==> lh_shade k n z IN lh_stage k h`;
  lh_check "LH_ARG_RECOVER" LH_ARG_RECOVER
    `!es p q g k w xs ys js.
       lh_compact_args p q g k w xs ys es js <=>
       ?ts. lh_arg_trace p q g k w xs ys es js ts`;
  lh_check "LH_ENDPOINT_RECOVER" LH_ENDPOINT_RECOVER
    `!e m r cap p q fs ps g k w i js a.
       lh_endpoint e m r cap p q fs ps g k w i js a <=>
       ?ts. lh_endpoint_trace e m r cap p q fs ps g k w i js a ts`;
  lh_check "LH_INPUT_RECOVER" LH_INPUT_RECOVER
    `!bs e m r cap p q fs ps h g k w a i js.
       lh_expose e m r cap p q fs ps h g k w a bs (lh_child i bs js) <=>
       ?ds ts. lh_input_trace e m r cap p q fs ps h g k w a bs i js ds ts`;
  lh_check "LH_FIELD_RECOVER" LH_FIELD_RECOVER
    `!zs e m r cap p q fs ps h g k w i js ss.
        lh_pos_fields e m r cap p q fs ps h g k w i js zs ss <=>
        ?slots ts. lh_field_trace e m r cap p q fs ps h g k w i js zs ss slots ts`;
  lh_check "LH_U4_VISIBLE" LH_U4_VISIBLE
    `!k:num->A->bool w e m r cap p h g c u a b d.
        oc_sizes k /\ lh_realization k w e m r cap /\ 0 < lh_leval r h /\
        lh_compact_domain p (lh_derives e m r cap) r cap h g c u a b /\
        lh_fits k w r c d
        ==> lh_visible k (lh_leval r h) (lh_eval k w r d b)`;
  lh_check "LH_U4_PUSH" LH_U4_PUSH
    `!k:num->A->bool w r c d b x.
        lh_fits k w r c d /\ x IN lh_el k (lh_eval k w r d b)
        ==> lh_fits k w r (lh_ext c b) (lh_push x d)`;
  lh_check "LH_INPUT_BOUNDS" LH_INPUT_BOUNDS
    `!bs k:num->A->bool w e e' m r cap p fs ps h g c u a i js ds ts d.
        oc_sizes k /\ lh_realization k w e m r cap /\ 0 < lh_leval r h /\
        lh_input_trace e' m r cap p (lh_derives e m r cap) fs ps h g c u a bs i js ds ts /\
        lh_fits k w r c d
        ==> lh_bounded k (lh_eval k w r) (lh_leval r h) d ds`;
  lh_check "LH_FIELD_BOUNDS" LH_FIELD_BOUNDS
    `!zs k:num->A->bool w e e' m r cap p fs ps h g c u i js ss slots ts d.
        oc_sizes k /\ lh_realization k w e m r cap /\ 0 < lh_leval r h /\
        lh_field_trace e' m r cap p (lh_derives e m r cap) fs ps h g c u i js zs ss slots ts /\
        lh_fits k w r c d
        ==> lh_layout k (lh_eval k w r) (lh_leval r h) d slots`;
  lh_check "LH_U4_RECOVER" LH_U4_RECOVER
    `!k:num->A->bool w e e' m r cap p fs ps h g c u i js zs ss.
       oc_sizes k /\ lh_realization k w e m r cap /\ 0 < lh_leval r h /\
       lh_pos_fields e' m r cap p (lh_derives e m r cap) fs ps h g c u i js zs ss
       ==> ?slots ts.
             lh_field_trace e' m r cap p (lh_derives e m r cap) fs ps h g c u i js zs ss slots ts /\
             (!d. lh_fits k w r c d
                  ==> lh_layout k (lh_eval k w r) (lh_leval r h) d slots)`;
  lh_check "LH_NO_SAMPLE" LH_NO_SAMPLE
    `!k:num->A->bool v d a es.
      lh_samples k v d (CONS a es) = {} <=>
      !x. x IN lh_el k (v d a) ==> lh_samples k v (lh_push x d) es = {}`;
  lh_check "LH_ONE_TUPLE" LH_ONE_TUPLE
    `!k:num->A->bool h.
       oc_sizes k /\ 0 < h ==> lh_small k h {lh_tuple k []}`;
  lh_check "LH_SAMPLES_SMALL" LH_SAMPLES_SMALL
    `!es k:num->A->bool v h d.
       oc_sizes k /\ 0 < h /\ lh_bounded k v h d es ==> lh_small k h (lh_samples k v d es)`;
  lh_check "LH_CHOICES_SMALL" LH_CHOICES_SMALL
    `!zs k:num->A->bool v h d.
       oc_sizes k /\ 0 < h /\ lh_layout k v h d zs ==> lh_small k h (lh_choices k v d zs)`;
  lh_check "LH_PORTS_SMALL" LH_PORTS_SMALL
    `!zs k:num->A->bool v h d j x.
       oc_sizes k /\ 0 < h /\ lh_layout k v h d zs /\ x IN lh_choices k v d zs
       ==> lh_small k h (lh_ports k v d zs j x)`;
  lh_check "LH_NUMBERED_PAIR" LH_NUMBERED_PAIR
    `!k:num->A->bool j x. oc_sizes k /\ lh_valid k x ==>
       lh_row_number k (lh_pair k (lh_nat k j) x) = j /\
       SND (lh_unpair k (lh_pair k (lh_nat k j) x)) = x`;
  lh_check "LH_SHAPE_SET_SMALL" LH_SHAPE_SET_SMALL
    `!k:num->A->bool v h d cs rows.
        oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j))
        ==> lh_small k h (lh_shape_set k v d cs rows) /\
            (!s. s IN lh_shape_set k v d cs rows ==> lh_small k h (lh_shape_ports k v d rows s))`;
  lh_check "LH_EXTEND_TUPLE_CONS" LH_EXTEND_TUPLE_CONS
    `!k:num->A->bool d x xs. oc_sizes k /\ lh_valid k x /\ ALL (lh_valid k) xs
       ==> lh_extend_tuple k d (lh_tuple k (CONS x xs)) =
           lh_extend_tuple k (lh_push x d) (lh_tuple k xs)`;
  lh_check "LH_BRANCH_TARGET" LH_BRANCH_TARGET
    `!k:num->A->bool v d i es ts zs j x y.
        oc_sizes k /\ lh_valid k y /\ y IN lh_samples k v d es
        ==> lh_pair k (lh_nat k j) y IN lh_ports k v d (CONS (lh_branch i es ts) zs) j x /\
            lh_port_target k v d (CONS (lh_branch i es ts) zs) j x (lh_pair k (lh_nat k j) y) =
            lh_index_at v (lh_extend_tuple k d y) i ts`;
  lh_check "LH_DIRECT_PORT" LH_DIRECT_PORT
    `!k:num->A->bool v d i ts j x.
        lh_ports k v d [lh_branch i [] ts] j x = {lh_pair k (lh_nat k j) (lh_tuple k [])}`;
  lh_check "LH_EMPTY_PORTS" LH_EMPTY_PORTS
    `!k:num->A->bool v d i ts j x a es.
       lh_el k (v d a) = {} ==> lh_ports k v d [lh_branch i (CONS a es) ts] j x = {}`;
  lh_check "LH_COMPACT_BOUND" LH_COMPACT_BOUND
    `!k:num->A->bool v h d cs rows owner result n u.
       oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
       (!s f g. s IN lh_shape_set k v d cs rows /\
                 (!x. x IN lh_shape_ports k v d rows s ==> f x = g x)
                 ==> n s f = n s g) /\
       (!s f. s IN lh_shape_set k v d cs rows /\
               (!x. x IN lh_shape_ports k v d rows s ==> f x IN lh_stage k h)
               ==> n s f IN lh_stage k h)
       ==> lh_small k h (lh_fiber (lh_compact_rules k v d cs rows owner result n) u)`;
  lh_check "LH_OPEN_ENV" LH_OPEN_ENV
    `!k:num->A->bool w r d ys b.
       lh_eval k w r d o lh_feed lh_var (APPEND ys [b]) =
       lh_push (lh_eval k w r d b) (lh_eval k w r d o lh_feed lh_var ys)`;
  lh_check "LH_ARG_SOUND" LH_ARG_SOUND
    `!es k:num->A->bool w e m r cap p g c u xs ys js ts d.
        oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r c d /\
        lh_arg_trace p (lh_derives e m r cap) g c u xs ys es js ts
        ==> lh_index_spine k (lh_eval k w r) (lh_eval k w r d o lh_feed lh_var ys)
                          es (MAP (lh_eval k w r d) ts)`;
  lh_check "LH_BLOCK_LAYOUT" LH_BLOCK_LAYOUT
    `!k:num->A->bool w e exp m r cap fs ps h vs.
        oc_sizes k /\ lh_realization k w e m r cap /\ 0 < lh_leval r h /\
        lh_positive e exp m r cap fs ps h vs
        ==> !i. i < LENGTH fs ==>
          ALL2 (\c ss. ?slots ts.
             lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
               fs ps h ps ps I i (lh_results c) (lh_fields c) ss slots ts /\
             (!d. lh_fits k w r ps d ==> lh_layout k (lh_eval k w r) (lh_leval r h) d slots))
             (lh_ctors (EL i fs)) (lh_shapes (EL i vs))`;
  lh_check "LH_ALONG_MONO" LH_ALONG_MONO
    `!es k:num->A->bool v d p q.
        lh_along k v d es p /\ (!u. p u ==> q u) ==> lh_along k v d es q`;
  lh_check "LH_GRAPH_STAGE" LH_GRAPH_STAGE
    `!k:num->A->bool h d f.
       oc_sizes k /\ lh_small k h d /\ (!x. x IN d ==> f x IN lh_stage k h)
       ==> lh_graph k d f IN lh_stage k h`;
  lh_check "LH_PREVIEW_SMALL" LH_PREVIEW_SMALL
    `!es k:num->A->bool v h d n t.
       oc_sizes k /\ 0 < h /\ lh_bounded k v h d es /\
       lh_along k v d es (\u. !m. m <= n ==> t m u IN lh_stage k h)
       ==> lh_preview k v d es n t IN lh_stage k h`;
  lh_check "LH_PI_POSITIVE" LH_PI_POSITIVE
    `!k:num->A->bool h a b.
       oc_sizes k /\ 0 < h /\ lh_visible k h a /\
       (!x. x IN lh_el k a ==> b x IN lh_class k h)
       ==> lh_pi k a b IN lh_class k h /\
           (lh_pi k a b IN lh_truths k <=> lh_collapses k a b) /\
           (lh_pi k a b = lh_top k <=> lh_collapses k a b) /\
           (~lh_collapses k a b ==> lh_proper k a b)`;
  lh_check "LH_BRANCH_STATUS" LH_BRANCH_STATUS
    `!es k:num->A->bool v h d f.
       oc_sizes k /\ 0 < h /\ lh_bounded k v h d es /\
       lh_along k v d es (\u. f u IN lh_class k h /\ ~(f u IN lh_truths k))
       ==> lh_branch_pi k v d es f IN lh_class k h /\
           (lh_branch_pi k v d es f IN lh_truths k <=> lh_samples k v d es = {}) /\
           (lh_branch_pi k v d es f = lh_top k <=> lh_samples k v d es = {})`;
  lh_check "LH_BRANCH_PROPER" LH_BRANCH_PROPER
    `!k:num->A->bool v h d a es f.
       oc_sizes k /\ 0 < h /\ lh_bounded k v h d (CONS a es) /\
       lh_along k v d (CONS a es) (\u. f u IN lh_class k h /\ ~(f u IN lh_truths k)) /\
       ~(lh_samples k v d (CONS a es) = {})
       ==> lh_proper k (v d a) (\x. lh_branch_pi k v (lh_push x d) es f)`;
  lh_check "LH_PREVIEW_READBACK" LH_PREVIEW_READBACK
    `!es k:num->A->bool v h d f n t.
       oc_sizes k /\ 0 < h /\ lh_bounded k v h d es /\
       lh_along k v d es (\u. f u IN lh_class k h /\ ~(f u IN lh_truths k)) /\
       lh_along k v d es (\u. !m. m <= n ==> t m u = lh_shade k m (f u))
       ==> lh_preview k v d es n t = lh_shade k n (lh_branch_pi k v d es f)`;
  lh_check "LH_ALONG_ALL" LH_ALONG_ALL
    `!es k:num->A->bool v d p. (!u. p u) ==> lh_along k v d es p`;
  lh_check "LH_FAMILY_STAGE" LH_FAMILY_STAGE
    `!k:num->A->bool h n us i.
        oc_sizes k /\ 0 < h ==> lh_family k n us i h IN lh_stage k h`;
  lh_check "LH_RETAIN_STAGE" LH_RETAIN_STAGE
    `!k:num->A->bool h x.
       oc_sizes k /\ 0 < h ==> lh_retain k h x IN lh_stage k h`;
  lh_check "LH_SEED_STAGE" LH_SEED_STAGE
    `!k:num->A->bool h b q.
       oc_sizes k /\ 0 < h /\ (!i. b i IN lh_stage k h)
       ==> lh_seed k h b q IN lh_stage k h`;
  lh_check "LH_FIRST_STAGE" LH_FIRST_STAGE
    `!k:num->A->bool h v d b n t zs.
       oc_sizes k /\ 0 < h /\ (!i. b i IN lh_stage k h) /\
       (!m q. m <= n ==> t m q IN lh_stage k h) /\ lh_layout k v h d zs
       ==> lh_first_view k v d b n t zs IN lh_stage k h`;
  lh_check "LH_LAYERS_STABLE" LH_LAYERS_STABLE
    `!k:num->A->bool h v d b rows n m q.
       m <= n ==> lh_layers k h v d b rows n m q = lh_level_view k h v d b rows m q`;
  lh_check "LH_PREVIEW_AGREE" LH_PREVIEW_AGREE
    `!es k:num->A->bool v d n f g.
        (!m u. m <= n ==> f m u = g m u)
        ==> lh_preview k v d es n f = lh_preview k v d es n g`;
  lh_check "LH_FIRST_AGREE" LH_FIRST_AGREE
    `!zs k:num->A->bool v d b n f g.
       (!m q. m <= n ==> f m q = g m q)
       ==> lh_first_view k v d b n f zs = lh_first_view k v d b n g zs`;
  lh_check "LH_VIEW_STEP" LH_VIEW_STEP
    `!k:num->A->bool h v d b rows q.
       lh_level_view k h v d b rows 0 q = lh_seed k h b q /\
       (!n. lh_level_view k h v d b rows (SUC n) q =
          lh_tuple k [lh_seed k h b q;
            lh_tuple k (MAP (lh_first_view k v d b n (lh_level_view k h v d b rows))
                            (rows (FST q)))])`;
  lh_check "LH_LAYERS_STAGE" LH_LAYERS_STAGE
    `!k:num->A->bool h v d b rows.
       oc_sizes k /\ 0 < h /\ lh_presents k h v d b rows ==>
       !n m q. lh_layers k h v d b rows n m q IN lh_stage k h`;
  lh_check "LH_LEVEL_STAGE" LH_LEVEL_STAGE
    `!k:num->A->bool h v d b rows n q.
       oc_sizes k /\ 0 < h /\ lh_presents k h v d b rows
       ==> lh_level_view k h v d b rows n q IN lh_stage k h`;
  lh_check "LH_SERIES_PACK" LH_SERIES_PACK
    `!k:num->A->bool h f.
       oc_sizes k /\ 0 < h /\ (!n. f n IN lh_stage k h)
       ==> lh_series k f IN lh_stage k h /\ lh_profile k h (lh_series k f) /\
           (!n. lh_get k (lh_series k f) (lh_nat k n) = f n)`;
  lh_check "LH_SEQUENCE_PACK" LH_SEQUENCE_PACK
    `!k:num->A->bool h v d b rows q.
        oc_sizes k /\ 0 < h /\ lh_presents k h v d b rows
        ==> lh_sequence k h v d b rows q IN lh_stage k h /\
            lh_profile k h (lh_sequence k h v d b rows q) /\
            (!n. lh_get k (lh_sequence k h v d b rows q) (lh_nat k n) =
                 lh_level_view k h v d b rows n q)`;
  lh_check "LH_SHOWS_READ" LH_SHOWS_READ
    `!k:num->A->bool h r n t z.
       oc_sizes k /\ lh_shows k h r n t z ==>
       (z IN lh_class k h /\ ~(z IN lh_truths k)) /\
       (!m. m <= n ==> lh_tag k 12 [r;t m] = lh_shade k m z)`;
  lh_check "LH_SEQUENCE_SHOWS" LH_SEQUENCE_SHOWS
    `!k:num->A->bool h v d b rows i js a s n.
       oc_sizes k /\ 0 < h /\ lh_presents k h v d b rows /\
       lh_data k h (lh_tag k 9 [b i;lh_sequence k h v d b rows (i,js)]) a s /\
       lh_ind_carrier k (b i) (lh_sequence k h v d b rows (i,js)) s
       ==> lh_shows k h (b i) n (\m. lh_level_view k h v d b rows m (i,js))
            (lh_ty k h (lh_tag k 9 [b i;lh_sequence k h v d b rows (i,js)]) a s)`;
  lh_check "LH_FIRST_READBACK" LH_FIRST_READBACK
    `!k:num->A->bool v h d b n t i es ts rest f.
       oc_sizes k /\ 0 < h /\ lh_bounded k v h d es /\
       lh_along k v d es
         (\u. lh_shows k h (b i) n (\m. t m (lh_index_at v u i ts)) (f u))
       ==> lh_first_view k v d b n t (CONS (lh_branch i es ts) rest) =
           lh_shade k n (lh_branch_pi k v d es f)`;
  lh_check "LH_NO_SELF_NODE" LH_NO_SELF_NODE
    `!k:num->A->bool h b d s z.
       oc_sizes k /\ lh_data k h b d s /\ z IN lh_el k (lh_ty k h b d s)
       ==> ~TC (lh_mem k) (lh_ty k h b d s) z`;
  lh_check "LH_MARKED_READ" LH_MARKED_READ
    `!k:num->A->bool h r p z n.
        oc_sizes k /\ 0 < h /\ lh_marked_data k h r p z
        ==> lh_visible k h z /\ lh_valid k r /\ lh_valid k (lh_get k p (lh_nat k n)) /\
            lh_shade k n z = lh_tag k 12 [r;lh_get k p (lh_nat k n)]`;
  lh_check "LH_MARKED_EQUAL" LH_MARKED_EQUAL
    `!k:num->A->bool h r p a u q b n.
        oc_sizes k /\ 0 < h /\ lh_marked_data k h r p a /\ lh_marked_data k h u q b /\
        lh_shade k n a = lh_shade k n b
        ==> r = u /\ lh_get k p (lh_nat k n) = lh_get k q (lh_nat k n)`;
  lh_check "LH_MARKED_SHARED" LH_MARKED_SHARED
    `!k:num->A->bool h r p a u q b x.
        oc_sizes k /\ lh_marked_data k h r p a /\ lh_marked_data k h u q b /\
        x IN lh_el k a /\ x IN lh_el k b ==> r = u /\ p = q`;
  lh_check "LH_LIST_OBSERVATION" LH_LIST_OBSERVATION
    `!k:num->A->bool h r a n.
        oc_sizes k /\ 0 < h /\ r IN lh_stage k h /\ lh_visible k h a
        ==> lh_get k (lh_list_profile k h r a) (lh_nat k (SUC n)) =
            lh_tuple k [lh_tuple k [r;lh_tuple k []];
                        lh_tuple k [lh_tag k 17 [];lh_shade k n a]]`;
  lh_check "LH_LIST_DISTINCT" LH_LIST_DISTINCT
    `!k:num->A->bool h r a b n.
       oc_sizes k /\ 0 < h /\ r IN lh_stage k h /\ lh_visible k h a /\ lh_visible k h b /\
       ~(lh_shade k n a = lh_shade k n b)
       ==> ~(lh_get k (lh_list_profile k h r a) (lh_nat k (SUC n)) =
             lh_get k (lh_list_profile k h r b) (lh_nat k (SUC n)))`;
  lh_check "LH_LIST_LIFT" LH_LIST_LIFT
    `!k:num->A->bool h r a b x y n.
       oc_sizes k /\ 0 < h /\ r IN lh_stage k h /\ lh_visible k h a /\ lh_visible k h b /\
       ~(lh_shade k n a = lh_shade k n b) /\
       lh_marked_data k h r (lh_list_profile k h r a) x /\
       lh_marked_data k h r (lh_list_profile k h r b) y
       ==> lh_visible k h x /\ lh_visible k h y /\
           ~(lh_shade k (SUC n) x = lh_shade k (SUC n) y) /\
           DISJOINT (lh_el k x) (lh_el k y)`;
  lh_check "LH_NESTED_LISTS" LH_NESTED_LISTS
    `!k:num->A->bool h r u p v q f g.
       oc_sizes k /\ 0 < h /\ r IN lh_stage k h /\ ~(u = v) /\
       lh_marked_data k h u p (f 0) /\ lh_marked_data k h v q (g 0) /\
       (!n. lh_marked_data k h r (lh_list_profile k h r (f n)) (f (SUC n))) /\
       (!n. lh_marked_data k h r (lh_list_profile k h r (g n)) (g (SUC n)))
       ==> !n. lh_visible k h (f n) /\ lh_visible k h (g n) /\
               ~(lh_shade k n (f n) = lh_shade k n (g n)) /\
               DISJOINT (lh_el k (f n)) (lh_el k (g n))`;
  lh_check "LH_UNUSED_PARAMETER" LH_UNUSED_PARAMETER
    `!k:num->A->bool h r a b.
       let p = \x:A. lh_sequence k h (\d t. x) (\i. x) (\i. r) (\i. [[]]) (0,[]) in
       p a = p b /\
       lh_node k (lh_tuple k [r;p a;lh_nat k 0]) [] =
       lh_node k (lh_tuple k [r;p b;lh_nat k 0]) []`;
  lh_check "LH_TWO_INPUTS_BLOCKED" LH_TWO_INPUTS_BLOCKED
    `!k:num->A->bool v d a b n t.
       oc_sizes k /\ v d a = lh_top k /\ v (lh_push (lh_star k) d) b = lh_bot k
       ==> ~(lh_el k (v d a) = {}) /\ lh_samples k v d [a;b] = {} /\
           lh_preview k v d [a;b] n t = lh_top k`;
  lh_check "LH_RETAIN_EQ" LH_RETAIN_EQ
    `!k:num->A->bool h x y. oc_sizes k ==>
       (lh_retain k h x = lh_retain k h y <=>
        x = y \/ ~(x IN lh_stage k h) /\ ~(y IN lh_stage k h))`;
  lh_check "LH_STAIR_ROWS" LH_STAIR_ROWS
    `!k:num->A->bool.
       (!w. lh_enabled (lh_stairs k) w) /\
       (!w. lh_out (lh_stairs k) w = (0,lh_nat k w)) /\
       (!w p. lh_input_at (lh_stairs k) w p = (0,p)) /\
       lh_positions (lh_stairs k) 0 = IMAGE (lh_nat k o SUC) (:num) /\
       lh_positions (lh_stairs k) (SUC 0) = {} /\
       (!n. lh_positions (lh_stairs k) (SUC (SUC n)) = {lh_nat k (SUC n)})`;
  lh_check "LH_STAIR_LABELLED" LH_STAIR_LABELLED
    `!k:num->A->bool. oc_sizes k ==>
        lh_labelled (lh_stairs k) (lh_nat k)
          (IMAGE (lh_nat k) (:num)) (IMAGE (lh_nat k) (:num))`;
  lh_check "LH_STAIR_SEED" LH_STAIR_SEED
    `!k:num->A->bool n. (0,lh_nat k (SUC n)) IN lh_generated (lh_stairs k)`;
  lh_check "LH_STAIR_ROOT" LH_STAIR_ROOT
    `!k:num->A->bool. oc_sizes k ==>
        (0,lh_nat k 0) IN lh_generated (lh_stairs k) /\
        INFINITE (lh_positions (lh_stairs k) 0)`;
  lh_check "LH_STAIR_SMALL" LH_STAIR_SMALL
    `!k:num->A->bool h. oc_sizes k /\ 0 < h ==>
        lh_small k h (lh_fiber (lh_stairs k) 0)`;
  lh_check "LH_STAIR_CASES" LH_STAIR_CASES
    `!k:num->A->bool j t.
        oc_sizes k /\ lh_stair_tree k j t
        ==> ([],lh_nat k j) IN t /\
            (!i. lh_nat k i IN lh_positions (lh_stairs k) j ==>
              ?u. lh_stair_tree k i u /\
                  (!xs y. (xs,y) IN u ==> (CONS (lh_nat k i) xs,y) IN t))`;
  lh_check "LH_STAIR_HEIGHT" LH_STAIR_HEIGHT
    `!k:num->A->bool. oc_sizes k ==> !n t. lh_stair_tree k (SUC n) t
        ==> ?xs y. LENGTH xs = n /\ (xs,y) IN t`;
  lh_check "LH_UNBOUNDED_TREE" LH_UNBOUNDED_TREE
    `!k:num->A->bool. oc_sizes k ==>
        ?t. lh_stair_tree k 0 t /\ (!n. ?xs y. LENGTH xs = n /\ (xs,y) IN t)`;;
