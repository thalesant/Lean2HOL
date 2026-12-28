(* Every theorem returned by the stage, including datatype packages. *)
let () =
  let results =
    [LH_CURRY_INPUTS; LH_READ_INPUTS; LH_INPUT_PRODUCT; LH_INPUT_TYPES; LH_CURRY_CONG;
     LH_CURRY_STAGE; LH_ELEMENT_VALID; LH_PAIR_VALID; LH_SAMPLE_VALID; LH_INPUT_FORM;
     LH_INPUT_VALID; LH_INPUT_BETA; LH_INPUT_ETA;
     LH_ASSEMBLE; LH_ASSEMBLE_CONG; LH_ASSEMBLE_STAGE; LH_SHAPE_LAYOUT; LH_STORED;
     LH_KIND_PAIR; LH_DIRECT_NODE; LH_KIND_STAGE; LH_STORED_STAGE; LH_DIRECT_RULES;
     LH_DIRECT_SMALL; LH_SHAPE_APPLICABLE; LH_SHAPE_CASES; LH_SHAPE_INDUCTION;
     LH_COMPACT_CASES; LH_PRED_RULES; LH_PRED_HEADER; LH_PRED_ERASE; LH_PRED_REALIZE;
     LH_PRED_INTRO_CASES; LH_DIRECT_HEADER; LH_DIRECT_READY; LH_DIRECT_PACK; LH_DIRECT_FIELDS;
     LH_DIRECT_CARRIER; LH_DIRECT_REALIZE;
     LH_WIRED; LH_ACTUAL_FIELDS; LH_FIELD_TUPLE; LH_CHILD_AT; LH_WIRED_CHOICE;
     LH_CHOICE_WIRED; LH_WIRED_LATER; LH_FIELD_UNPACK; LH_FIELD_REPACK; LH_COMPACT_APPLICABLE;
     LH_CONNECTED; LH_CONNECT; LH_COMPACT_FIELDS; LH_COMPACT_CONSTRUCT;
     LH_RUN_ARGS; LH_RUN_APPEND; LH_RUN_APPS; LH_RUN_CALL; LH_RUN_METHOD; LH_METHOD_EXT;
     LH_COMPACT_METHODS; LH_DISTINGUISHES; LH_COMPACT_RECOVER; LH_METHOD_COMPATIBLE;
     LH_ORIGINAL_TAG; LH_DIRECT_DISTINGUISHES; LH_WALK_FIELDS; LH_WALK_FIELDS_OFFSET;
     LH_MAP_COORDINATE; LH_WHOLE_INDEX; LH_PROOF_FIELD_VALUE; LH_SINGLETON_RECOVER;
     LH_EMPTY_DISTINGUISHES; LH_SINGLETON_DISTINGUISHES; LH_METHOD_ROW; LH_PROOF_METHOD_ROW;
     LH_SELECT_FIELD; LH_PROJECT_NODE; LH_PROJECT_STAR; LH_TELESCOPE_VALUES; LH_CALL_NOT_PI;
     LH_TELESCOPE_STEP; LH_TELESCOPE_SUB; LH_TELESCOPE_FREE; LH_TELESCOPE_ADVANCE;
     LH_PROOF_IS_STAR; LH_PROJECTS; LH_PROJECTS_CONS; LH_RESIDUAL; LH_RESIDUAL_STEP;
     LH_RESIDUAL_NEXT; LH_LEGAL_ZERO; LH_LEGAL_RESIDUAL; LH_SUPPLIED; LH_SUPPLIED_PREFIX;
     LH_SPINE_VALUES; LH_PREFIX_VALUES; LH_RECORD_CASES; LH_PROJECTION_TABLE;
     LH_NODE_NOT_STAR; LH_START_FIELDS; LH_FIELD_MOVE; LH_PUBLIC_FIELDS;
     LH_BUILDS; LH_HAS_VALUE; LH_BUILT_SELECT; LH_PUBLIC_BETA; LH_RECORD_READ;
     LH_REBUILD_VALUE; LH_UNIQUE_SINGLE; LH_PUBLIC_ETA;
     LH_OPEN_FIELDS; LH_OPEN_METHOD; LH_ROW_ARGS; LH_OPEN_APPS; LH_EVAL_ROW;
     LH_ARGUMENT_VALUES; LH_STORED_ROW_VALUE; LH_SUFFIX; LH_PARTIAL; LH_PARTIAL_APPLICATION;
     LH_INSTALLED_PEERS; LH_ROW_OWNER; LH_PUBLIC_OPERATIONS; LH_MAJOR_VALUE; LH_PEER_EQUATION;
     LH_PUBLIC_IOTA; LH_PUBLIC_LAWS; LH_STABLE_OPERATIONS;
     LH_DOMAIN_VALUE; LH_TRACE_INDICES; LH_TRACE_PUSH; LH_HEADER_AT; LH_ENDPOINT_VALUE;
     LH_TRACE_PRODUCT; LH_U4_CAP; LH_INPUT_CAP; LH_FIELD_CAP; LH_LAYOUT_HEIGHT; LH_ORDERED_AT;
     LH_ORDERED_ROWS; LH_ORDERED_TABLE; LH_ORDERED_PRESENTS; LH_DIRECT_CONNECTED;
     LH_PRED_CONNECTED; LH_DIRECT_CASES; LH_COMPACT_INDUCTION; LH_COMPLETE_PEER;
     LH_ALIGNED; LH_MATCH_GIVEN; LH_WALK_STEP; LH_PUSH_OMIT; LH_WRITTEN_ROW;
     LH_WRITTEN_INDICES; LH_MATCH_TUPLE; LH_WRITTEN_INSTANCE; LH_DATA_METHODS;
     LH_DIRECT_PAIR; LH_SPECIAL_PAIR; LH_PAIR_SOURCE_ROWS; LH_SPECIAL_SOURCE_ROW;
     LH_SPECIAL_MAJOR; LH_TOKEN_SHAPE; LH_TOKEN_INDEX; LH_HIDDEN_INDEX; LH_EMPTY_SOURCE;
     LH_EMPTY_DIRECT; LH_DEPENDENT_RECORD; LH_DEPENDENT_TRAVERSE; LH_SIMPLE_INTRO;
     LH_SIMPLE_CHILD; LH_PAIR_GENERATES; LH_PAIR_SLOTS; LH_PAIR_DIRECT; LH_DIRECT_ONE_FIELD;
     LH_SPECIAL_COMPUTES] in
  if List.length results <> 175 || List.length (List.sort_uniq compare results) <> 175
  then failwith "Stage 9 inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 9 result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_CURRY_CONG" LH_CURRY_CONG
    `!es k:num->A->bool v d f g.
        (!t. t IN lh_samples k v d es ==> f t = g t)
        ==> lh_curry_inputs k v d es f = lh_curry_inputs k v d es g`;
  lh_check "LH_CURRY_STAGE" LH_CURRY_STAGE
    `!es k:num->A->bool v i d f.
        oc_sizes k /\ 0 < i /\ lh_bounded k v i d es /\
        (!t. t IN lh_samples k v d es ==> f t IN lh_stage k i)
        ==> lh_curry_inputs k v d es f IN lh_stage k i`;
  lh_check "LH_ELEMENT_VALID" LH_ELEMENT_VALID
    `!k:num->A->bool i a x.
       oc_sizes k /\ a IN lh_class k i /\ x IN lh_el k a ==> lh_valid k x`;
  lh_check "LH_PAIR_VALID" LH_PAIR_VALID
    `!k:num->A->bool x y. oc_sizes k /\ lh_valid k x /\ lh_valid k y
        ==> lh_valid k (lh_pair k x y)`;
  lh_check "LH_SAMPLE_VALID" LH_SAMPLE_VALID
    `!es k:num->A->bool v d b t.
        oc_sizes k /\ lh_input_types k v d es b /\ t IN lh_samples k v d es
        ==> lh_valid k t`;
  lh_check "LH_INPUT_FORM" LH_INPUT_FORM
    `!es k:num->A->bool v i d b j.
        oc_sizes k /\ lh_bounded k v i d es /\ (j = 0 \/ i <= j) /\
        (!t. t IN lh_samples k v d es ==> b t IN lh_class k j)
        ==> lh_input_types k v d es b /\ lh_input_product k v d es b IN lh_class k j`;
  lh_check "LH_INPUT_VALID" LH_INPUT_VALID
    `!k:num->A->bool v d h t b x y i j.
        oc_sizes k /\
        lh_typed k i j (v d h)
          (\x. lh_input_product k v (lh_push x d) t (b o lh_pair k x)) /\
        lh_input_types k v (lh_push x d) t (b o lh_pair k x) /\
        x IN lh_el k (v d h) /\ y IN lh_samples k v (lh_push x d) t
        ==> lh_unpair k (lh_pair k x y) = (x,y)`;
  lh_check "LH_INPUT_BETA" LH_INPUT_BETA
    `!es k:num->A->bool v d b f.
        oc_sizes k /\ lh_input_types k v d es b /\
        (!t. t IN lh_samples k v d es ==> f t IN lh_el k (b t))
        ==> lh_curry_inputs k v d es f IN lh_el k (lh_input_product k v d es b) /\
            (!t. t IN lh_samples k v d es ==>
                lh_read_inputs k es (lh_curry_inputs k v d es f) t = f t)`;
  lh_check "LH_INPUT_ETA" LH_INPUT_ETA
    `!es k:num->A->bool v d b z.
        oc_sizes k /\ lh_input_types k v d es b /\
        z IN lh_el k (lh_input_product k v d es b)
        ==> (!t. t IN lh_samples k v d es ==> lh_read_inputs k es z t IN lh_el k (b t)) /\
            lh_curry_inputs k v d es (lh_read_inputs k es z) = z`;
  lh_check "LH_ASSEMBLE_CONG" LH_ASSEMBLE_CONG
    `!zs k:num->A->bool v d j x f g p.
       (!y. y IN lh_ports k v d zs j x ==> f y = g y)
       ==> lh_assemble k v d zs j x f p = lh_assemble k v d zs j x g p`;
  lh_check "LH_ASSEMBLE_STAGE" LH_ASSEMBLE_STAGE
    `!zs k:num->A->bool v i d j x f p.
       oc_sizes k /\ 0 < i /\ lh_layout k v i d zs /\ x IN lh_choices k v d zs /\
       (!y. y IN lh_ports k v d zs j x ==> f y IN lh_stage k i)
       ==> ALL (\y. y IN lh_stage k i) (lh_assemble k v d zs j x f p)`;
  lh_check "LH_SHAPE_LAYOUT" LH_SHAPE_LAYOUT
    `!k:num->A->bool v h d cs rows s.
       oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
       s IN lh_shape_set k v d cs rows
       ==> lh_row_number k s IN cs /\
           SND (lh_unpair k s) IN lh_choices k v d (rows (lh_row_number k s))`;
  lh_check "LH_KIND_STAGE" LH_KIND_STAGE
    `!k:num->A->bool h v d b tab q.
       oc_sizes k /\ 0 < h /\ lh_presents k h v d b tab
       ==> ALL (\x. x IN lh_stage k h) (lh_kind_pair k h v d b tab q)`;
  lh_check "LH_STORED_STAGE" LH_STORED_STAGE
    `!k:num->A->bool h v d cs rows s f p.
       oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
       s IN lh_shape_set k v d cs rows /\
       (!x. x IN lh_shape_ports k v d rows s ==> f x IN lh_stage k h)
       ==> ALL (\x. x IN lh_stage k h) (lh_stored k v d rows s f p)`;
  lh_check "LH_DIRECT_SMALL" LH_DIRECT_SMALL
    `!k:num->A->bool h v d b tab cs rows owner result tag q.
       oc_sizes k /\ 0 < h /\ lh_presents k h v d b tab /\
       (!j. j IN cs ==> lh_layout k v h d (rows j))
       ==> lh_small k h
            (lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q)`;
  lh_check "LH_SHAPE_APPLICABLE" LH_SHAPE_APPLICABLE
    `!s:A->bool b i:A->I j n a f.
        lh_applicable (lh_shape_rules s b i j n) (a,f) <=>
        a IN s /\ (!x. x IN b a ==> f x IN lh_fiber (lh_shape_rules s b i j n) (j a x))`;
  lh_check "LH_SHAPE_CASES" LH_SHAPE_CASES
    `!s:A->bool b i:A->I j n q z.
        z IN lh_fiber (lh_shape_rules s b i j n) q <=>
        ?a f. a IN s /\
              (!x. x IN b a ==> f x IN lh_fiber (lh_shape_rules s b i j n) (j a x)) /\
              q = i a /\ z = n a f`;
  lh_check "LH_SHAPE_INDUCTION" LH_SHAPE_INDUCTION
    `!s:A->bool b i:A->I j n p.
       (!a f. a IN s /\
              (!x. x IN b a ==> f x IN lh_fiber (lh_shape_rules s b i j n) (j a x)) /\
              (!x. x IN b a ==> p (j a x) (f x))
              ==> p (i a) (n a f))
       ==> !q z. z IN lh_fiber (lh_shape_rules s b i j n) q ==> p q z`;
  lh_check "LH_COMPACT_CASES" LH_COMPACT_CASES
    `!k:num->A->bool v d cs rows owner result n q z.
       z IN lh_fiber (lh_compact_rules k v d cs rows owner result n) q <=>
       ?s f. s IN lh_shape_set k v d cs rows /\
             (!x. x IN lh_shape_ports k v d rows s ==>
                 f x IN lh_fiber (lh_compact_rules k v d cs rows owner result n)
                                 (lh_shape_target k v d rows s x)) /\
             q = lh_shape_index k v d owner result s /\ z = n s f`;
  lh_check "LH_PRED_ERASE" LH_PRED_ERASE
    `!k:num->A->bool v d cs rows owner result q z.
       z IN lh_fiber (lh_pred_rules k v d cs rows owner result) q ==> z = lh_star k`;
  lh_check "LH_PRED_REALIZE" LH_PRED_REALIZE
    `!k:num->A->bool v d cs rows owner result q.
       oc_sizes k ==>
       lh_pred_header k v d cs rows owner result q IN lh_class k 0 /\
       lh_el k (lh_pred_header k v d cs rows owner result q) =
         lh_fiber (lh_pred_rules k v d cs rows owner result) q`;
  lh_check "LH_PRED_INTRO_CASES" LH_PRED_INTRO_CASES
    `!k:num->A->bool v d cs rows owner result q.
       lh_star k IN lh_fiber (lh_pred_rules k v d cs rows owner result) q <=>
       ?s. s IN lh_shape_set k v d cs rows /\
           q = lh_shape_index k v d owner result s /\
           (!x. x IN lh_shape_ports k v d rows s ==>
                lh_star k IN lh_fiber (lh_pred_rules k v d cs rows owner result)
                                     (lh_shape_target k v d rows s x))`;
  lh_check "LH_DIRECT_PACK" LH_DIRECT_PACK
    `!k:num->A->bool h v d b tab cs rows owner result tag q.
       lh_direct_ready k h v d b tab cs rows ==>
       lh_code k (lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q)
         IN lh_stage k h /\
       lh_elts k (lh_code k (lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q)) =
         lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q`;
  lh_check "LH_DIRECT_FIELDS" LH_DIRECT_FIELDS
    `!k:num->A->bool h v d b tab cs rows owner result tag s f.
       lh_direct_ready k h v d b tab cs rows /\
       lh_applicable (lh_direct_rules k h v d b tab cs rows owner result tag) (s,f)
       ==> ALL (lh_valid k) (lh_stored k v d rows s f F)`;
  lh_check "LH_DIRECT_CARRIER" LH_DIRECT_CARRIER
    `!k:num->A->bool h v d b tab cs rows owner result tag q.
       lh_direct_ready k h v d b tab cs rows ==>
       lh_ind_carrier k (b (FST q)) (lh_sequence k h v d b tab q)
         (lh_code k (lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q))`;
  lh_check "LH_DIRECT_REALIZE" LH_DIRECT_REALIZE
    `!k:num->A->bool h v d b tab cs rows owner result tag desc q.
       lh_direct_ready k h v d b tab cs rows /\ desc q IN lh_stage k h
       ==> lh_direct_header k h v d b tab cs rows owner result tag desc q IN lh_class k h /\
           lh_el k (lh_direct_header k h v d b tab cs rows owner result tag desc q) =
              lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q`;
  lh_check "LH_WIRED_CHOICE" LH_WIRED_CHOICE
    `!zs k:num->A->bool v d j x b.
       lh_wired k v d zs j x b ==> x IN lh_choices k v d zs`;
  lh_check "LH_CHOICE_WIRED" LH_CHOICE_WIRED
    `!zs k:num->A->bool v d j x b i l.
       oc_sizes k /\ 0 < i /\ lh_layout k v i d zs /\ x IN lh_choices k v d zs /\
       (l = 0 \/ i <= l) /\ (!y. y IN lh_ports k v d zs j x ==> b y IN lh_class k l)
       ==> lh_wired k v d zs j x b`;
  lh_check "LH_WIRED_LATER" LH_WIRED_LATER
    `!zs k:num->A->bool v d j x b y.
       oc_sizes k /\ lh_wired k v d zs j x b /\ y IN lh_ports k v d zs j x
       ==> j <= lh_row_number k y`;
  lh_check "LH_FIELD_UNPACK" LH_FIELD_UNPACK
    `!zs k:num->A->bool v d j x b f.
       oc_sizes k /\ lh_wired k v d zs j x b /\
       (!y. y IN lh_ports k v d zs j x ==> f y IN lh_el k (b y))
       ==> lh_actual_fields k v d zs j x b (lh_assemble k v d zs j x f F) /\
           lh_field_tuple k zs (lh_assemble k v d zs j x f F) = x /\
           (!y. y IN lh_ports k v d zs j x ==>
                lh_child_at k zs j (lh_assemble k v d zs j x f F) y = f y)`;
  lh_check "LH_FIELD_REPACK" LH_FIELD_REPACK
    `!zs k:num->A->bool v d j x b ys.
       oc_sizes k /\ lh_wired k v d zs j x b /\ lh_actual_fields k v d zs j x b ys
       ==> (!y. y IN lh_ports k v d zs j x ==>
                lh_child_at k zs j ys y IN lh_el k (b y)) /\
           lh_assemble k v d zs j x (lh_child_at k zs j ys) F = ys`;
  lh_check "LH_COMPACT_APPLICABLE" LH_COMPACT_APPLICABLE
    `!k:num->A->bool v d cs rows owner result n s f.
       lh_applicable (lh_compact_rules k v d cs rows owner result n) (s,f) <=>
       s IN lh_shape_set k v d cs rows /\
       (!y. y IN lh_shape_ports k v d rows s ==>
          f y IN lh_fiber (lh_compact_rules k v d cs rows owner result n)
                          (lh_shape_target k v d rows s y))`;
  lh_check "LH_CONNECT" LH_CONNECT
    `!k:num->A->bool v d cs rows owner result n c i l.
       oc_sizes k /\ 0 < i /\ (!j. j IN cs ==> lh_layout k v i d (rows j)) /\
       (l = 0 \/ i <= l) /\
       (!s y. s IN lh_shape_set k v d cs rows /\ y IN lh_shape_ports k v d rows s ==>
         c (lh_shape_target k v d rows s y) IN lh_class k l /\
         lh_el k (c (lh_shape_target k v d rows s y)) =
           lh_fiber (lh_compact_rules k v d cs rows owner result n)
                    (lh_shape_target k v d rows s y))
       ==> lh_connected k v d cs rows owner result n c`;
  lh_check "LH_COMPACT_FIELDS" LH_COMPACT_FIELDS
    `!k:num->A->bool v d cs rows owner result n c s f.
       oc_sizes k /\ lh_connected k v d cs rows owner result n c /\
       lh_applicable (lh_compact_rules k v d cs rows owner result n) (s,f)
       ==> lh_actual_fields k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s))
             (c o lh_shape_target k v d rows s) (lh_stored k v d rows s f F) /\
           s = lh_pair k (lh_nat k (lh_row_number k s))
             (lh_field_tuple k (rows (lh_row_number k s)) (lh_stored k v d rows s f F)) /\
           (!y. y IN lh_shape_ports k v d rows s ==>
            lh_child_at k (rows (lh_row_number k s)) 0 (lh_stored k v d rows s f F) y = f y)`;
  lh_check "LH_COMPACT_CONSTRUCT" LH_COMPACT_CONSTRUCT
    `!k:num->A->bool v d cs rows owner result n c s ys.
       oc_sizes k /\ lh_connected k v d cs rows owner result n c /\
       s IN lh_shape_set k v d cs rows /\
       lh_actual_fields k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s))
             (c o lh_shape_target k v d rows s) ys
       ==> ?f. lh_applicable (lh_compact_rules k v d cs rows owner result n) (s,f) /\
               lh_stored k v d rows s f F = ys /\
               n s f IN lh_fiber (lh_compact_rules k v d cs rows owner result n)
                                  (lh_shape_index k v d owner result s)`;
  lh_check "LH_RUN_APPEND" LH_RUN_APPEND
    `!xs k:num->A->bool z ys.
        lh_run_args k z (APPEND xs ys) = lh_run_args k (lh_run_args k z xs) ys`;
  lh_check "LH_RUN_APPS" LH_RUN_APPS
    `!xs k:num->A->bool w r d f.
        lh_eval k w r d (lh_apps f xs) =
        lh_run_args k (lh_eval k w r d f) (MAP (lh_eval k w r d) xs)`;
  lh_check "LH_RUN_CALL" LH_RUN_CALL
    `!k:num->A->bool w r d f us xs.
        lh_eval k w r d (lh_call f us xs) =
        lh_run_args k (w (lh_global f (MAP (lh_leval r) us)) []) (MAP (lh_eval k w r d) xs)`;
  lh_check "LH_METHOD_EXT" LH_METHOD_EXT
    `!k:num->A->bool v d rows m s f a b.
       (!x. x IN lh_shape_ports k v d rows s ==> a x = b x)
       ==> lh_run_method k v d rows m (s,f) a = lh_run_method k v d rows m (s,f) b`;
  lh_check "LH_COMPACT_METHODS" LH_COMPACT_METHODS
    `!k:num->A->bool v d cs rows owner result n m p.
       (!s f a. lh_applicable (lh_compact_rules k v d cs rows owner result n) (s,f) /\
                (!x. x IN lh_shape_ports k v d rows s ==>
                   a x IN p (lh_shape_target k v d rows s x,f x))
                ==> lh_run_method k v d rows m (s,f) a IN
                    p (lh_shape_index k v d owner result s,n s f))
       ==> lh_methods (lh_compact_rules k v d cs rows owner result n) p
                      (lh_run_method k v d rows m)`;
  lh_check "LH_COMPACT_RECOVER" LH_COMPACT_RECOVER
    `!k:num->A->bool v d cs rows owner result n c s f t g.
       oc_sizes k /\ lh_connected k v d cs rows owner result n c /\
       lh_applicable (lh_compact_rules k v d cs rows owner result n) (s,f) /\
       lh_applicable (lh_compact_rules k v d cs rows owner result n) (t,g) /\
       lh_row_number k s = lh_row_number k t /\
       lh_stored k v d rows s f F = lh_stored k v d rows t g F
       ==> s = t /\ (!x. x IN lh_shape_ports k v d rows s ==> f x = g x)`;
  lh_check "LH_METHOD_COMPATIBLE" LH_METHOD_COMPATIBLE
    `!k:num->A->bool v d cs rows owner result n c p m.
       oc_sizes k /\ lh_connected k v d cs rows owner result n c /\
       lh_distinguishes k v d rows (lh_compact_rules k v d cs rows owner result n)
       ==> lh_compatible (lh_compact_rules k v d cs rows owner result n) p
                         (lh_run_method k v d rows m)`;
  lh_check "LH_ORIGINAL_TAG" LH_ORIGINAL_TAG
    `!k:num->A->bool r p i j xs ys.
       oc_sizes k /\ lh_valid k r /\ lh_valid k p /\
       ALL (lh_valid k) xs /\ ALL (lh_valid k) ys
       ==> (lh_node k (lh_tuple k [r;p;lh_nat k i]) xs =
            lh_node k (lh_tuple k [r;p;lh_nat k j]) ys <=> i = j /\ xs = ys)`;
  lh_check "LH_DIRECT_DISTINGUISHES" LH_DIRECT_DISTINGUISHES
    `!k:num->A->bool h v d b tab cs rows owner result tag.
       lh_direct_ready k h v d b tab cs rows /\
       (!i j. i IN cs /\ j IN cs /\ owner i = owner j /\ tag i = tag j ==> i = j)
       ==> lh_distinguishes k v d rows
             (lh_direct_rules k h v d b tab cs rows owner result tag)`;
  lh_check "LH_WALK_FIELDS_OFFSET" LH_WALK_FIELDS_OFFSET
    `!zs k:num->A->bool w r d ys u i.
       lh_walk_fields k w r d zs ys u ==> u (LENGTH zs + i) = d i`;
  lh_check "LH_MAP_COORDINATE" LH_MAP_COORDINATE
    `!js f:lh_term->A g t. MAP f js = MAP g js /\ MEM t js ==> f t = g t`;
  lh_check "LH_WHOLE_INDEX" LH_WHOLE_INDEX
    `!zs k:num->A->bool w r d x y xs ys u v js.
       lh_walk_fields k w r (lh_push x d) zs xs u /\ lh_walk_fields k w r (lh_push y d) zs ys v /\
       MAP (lh_eval k w r u) js = MAP (lh_eval k w r v) js /\ MEM (lh_var (LENGTH zs)) js
       ==> x = y`;
  lh_check "LH_PROOF_FIELD_VALUE" LH_PROOF_FIELD_VALUE
    `!k:num->A->bool w e m r cap g d a.
       oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
       lh_proof_field e m r cap g a ==> lh_eval k w r d a IN lh_class k 0`;
  lh_check "LH_SINGLETON_RECOVER" LH_SINGLETON_RECOVER
    `!zs k:num->A->bool w e m r cap g js d xs ys u v.
       oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
       lh_singleton_fields e m r cap g js zs /\
       lh_walk_fields k w r d zs xs u /\ lh_walk_fields k w r d zs ys v /\
       MAP (lh_eval k w r u) js = MAP (lh_eval k w r v) js
       ==> xs = ys`;
  lh_check "LH_EMPTY_DISTINGUISHES" LH_EMPTY_DISTINGUISHES
    `!k:num->A->bool v d rows owner result n.
       lh_distinguishes k v d rows (lh_compact_rules k v d {} rows owner result n)`;
  lh_check "LH_SINGLETON_DISTINGUISHES" LH_SINGLETON_DISTINGUISHES
    `!k:num->A->bool w e m r cap g js u zs v d rows owner result j.
       oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g u /\
       lh_singleton_fields e m r cap g js zs /\
       (!s f. lh_applicable (lh_pred_rules k v d {j} rows owner result) (s,f)
          ==> lh_row_number k s = j /\
              ?t. lh_walk_fields k w r u zs (lh_stored k v d rows s f F) t /\
                  MAP (lh_eval k w r t) js = SND (lh_shape_index k v d owner result s))
       ==> lh_distinguishes k v d rows (lh_pred_rules k v d {j} rows owner result)`;
  lh_check "LH_METHOD_ROW" LH_METHOD_ROW
    `!k:num->A->bool v d cs rows owner result n c p m s f.
       let sys = lh_compact_rules k v d cs rows owner result n in
       let act = lh_run_method k v d rows m in
       let ans = lh_answer sys p act in
       oc_sizes k /\ lh_connected k v d cs rows owner result n c /\
       lh_methods sys p act /\ lh_distinguishes k v d rows sys /\ lh_applicable sys (s,f)
       ==> ans (lh_shape_index k v d owner result s,n s f) =
           lh_run_args k (lh_run_args k (m (lh_row_number k s)) (lh_stored k v d rows s f F))
             (lh_stored k v d rows s (\x. ans (lh_shape_target k v d rows s x,f x)) T)`;
  lh_check "LH_PROOF_METHOD_ROW" LH_PROOF_METHOD_ROW
    `!k:num->A->bool v d cs rows owner result n c m w.
       let sys = lh_compact_rules k v d cs rows owner result n in
       let act = lh_run_method k v d rows m in
       let p = \q. lh_el k (c q) in
       oc_sizes k /\ (!q. q IN lh_generated sys ==> c q IN lh_class k 0) /\
       lh_methods sys p act /\ lh_applicable sys w
       ==> lh_answer sys p act (lh_out sys w) = act w (lh_answer sys p act o lh_input_at sys w)`;
  lh_check "LH_PROJECT_NODE" LH_PROJECT_NODE
    `!k:num->A->bool l ys i. oc_sizes k /\ lh_valid k l /\ ALL (lh_valid k) ys
       ==> lh_select_field k i (lh_node k l ys) = EL i ys`;
  lh_check "LH_PROJECT_STAR" LH_PROJECT_STAR
    `!k:num->A->bool i. oc_sizes k ==> lh_select_field k i (lh_star k) = lh_star k`;
  lh_check "LH_CALL_NOT_PI" LH_CALL_NOT_PI
    `!xs f us a b. ~(lh_call f us xs = lh_pi_tm a b)`;
  lh_check "LH_TELESCOPE_STEP" LH_TELESCOPE_STEP
    `!k:num->A->bool w r d a b ys.
        lh_telescope_values k w r d (lh_pi_tm a b) ys ==>
        ?x xs. ys = CONS x xs /\ x IN lh_el k (lh_eval k w r d a) /\
               lh_telescope_values k w r (lh_push x d) b xs`;
  lh_check "LH_TELESCOPE_SUB" LH_TELESCOPE_SUB
    `!ys k:num->A->bool w r d t s.
       lh_telescope_values k w r (lh_eval k w r d o s) t ys
       ==> lh_telescope_values k w r d (lh_sub s t) ys`;
  lh_check "LH_TELESCOPE_FREE" LH_TELESCOPE_FREE
    `!ys k:num->A->bool w r d u t.
       lh_telescope_values k w r d t ys /\ (!i. lh_uses i t ==> d i = u i)
       ==> lh_telescope_values k w r u t ys`;
  lh_check "LH_TELESCOPE_ADVANCE" LH_TELESCOPE_ADVANCE
    `!k:num->A->bool w r d b ys y t.
       lh_telescope_values k w r (lh_push y d) b ys /\
       (y = lh_eval k w r d t \/ ~lh_uses 0 b)
       ==> lh_telescope_values k w r d (lh_plug t b) ys`;
  lh_check "LH_PROOF_IS_STAR" LH_PROOF_IS_STAR
    `!k:num->A->bool a y.
        oc_sizes k /\ a IN lh_class k 0 /\ y IN lh_el k a ==> y = lh_star k`;
  lh_check "LH_PROJECTS_CONS" LH_PROJECTS_CONS
    `!k:num->A->bool w f z i y ys.
       lh_projects k w f z i (CONS y ys) ==>
       w (lh_projection f i) [z] = lh_select_field k i z /\
       (~(z = lh_star k) ==> lh_select_field k i z = y) /\ lh_projects k w f z (SUC i) ys`;
  lh_check "LH_RESIDUAL_STEP" LH_RESIDUAL_STEP
    `!k:num->A->bool w r g f x h i a b d.
       oc_sizes k /\ lh_residual k w r g f x h i (lh_pi_tm a b) /\ lh_fits k w r g d
       ==> (lh_eval k w r d x = lh_star k ==> lh_leval r h = 0) /\
           ?y ys. y IN lh_el k (lh_eval k w r d a) /\
             lh_telescope_values k w r (lh_push y d) b ys /\
             lh_projects k w f (lh_eval k w r d x) (SUC i) ys /\
             (lh_eval k w r d (lh_proj_tm f i x) = y \/
              lh_leval r h = 0 /\ lh_eval k w r d (lh_proj_tm f i x) = lh_star k)`;
  lh_check "LH_RESIDUAL_NEXT" LH_RESIDUAL_NEXT
    `!k:num->A->bool w r g f x h i a b.
       oc_sizes k /\ lh_residual k w r g f x h i (lh_pi_tm a b) /\
       (~lh_uses 0 b \/ (!d. lh_fits k w r g d /\ lh_leval r h = 0
                       ==> lh_eval k w r d a IN lh_class k 0))
       ==> lh_residual k w r g f x h (SUC i) (lh_plug (lh_proj_tm f i x) b)`;
  lh_check "LH_LEGAL_ZERO" LH_LEGAL_ZERO
    `!k:num->A->bool w r cap p q g f x h i a.
       oc_sizes k /\ lh_premises k w r q p /\ lh_legal r cap p g f x h i a
       ==> !d. lh_fits k w r g d /\ lh_leval r h = 0 ==> lh_eval k w r d a IN lh_class k 0`;
  lh_check "LH_LEGAL_RESIDUAL" LH_LEGAL_RESIDUAL
    `!k:num->A->bool w r cap p g f x h i a.
       oc_sizes k /\ lh_premises k w r (lh_residual k w r) p /\ lh_legal r cap p g f x h i a
       ==> !d. lh_fits k w r g d ==>
          (lh_eval k w r d x = lh_star k ==> lh_eval k w r d a IN lh_class k 0) /\
          lh_eval k w r d (lh_proj_tm f i x) IN lh_el k (lh_eval k w r d a)`;
  lh_check "LH_SPINE_VALUES" LH_SPINE_VALUES
    `!xs k:num->A->bool w r cap p q g d f a t.
       lh_premises k w r q p /\ lh_fits k w r g d /\ lh_spine r cap p g f a xs t
       ==> lh_supplied k w r d a xs t`;
  lh_check "LH_PREFIX_VALUES" LH_PREFIX_VALUES
    `!k:num->A->bool w e m r cap p q g d f us xs t.
       lh_premises k w r q p /\ lh_fits k w r g d /\ lh_prefix e m r cap p g f us xs t
       ==> lh_supplied_prefix k w e m r cap d f us xs t`;
  lh_check "LH_NODE_NOT_STAR" LH_NODE_NOT_STAR
    `!k:num->A->bool l ys. oc_sizes k /\ lh_valid k l /\ ALL (lh_valid k) ys
       ==> ~(lh_node k l ys = lh_star k)`;
  lh_check "LH_START_FIELDS" LH_START_FIELDS
    `!k:num->A->bool w e m r cap d f us a c ps js t out z.
       oc_sizes k /\ lh_record_cases k w e m r cap /\ lh_projection_table k w e m r cap /\
       lh_single e m r cap f us a c /\ LENGTH ps = LENGTH (lh_pars a) /\
       LENGTH js = LENGTH (lh_indices a) /\
       lh_supplied_prefix k w e m r cap d (lh_cname c) us ps t /\
       lh_supplied_prefix k w e m r cap d f us (APPEND ps js) out /\
       z IN lh_el k (lh_eval k w r d (lh_call f us (APPEND ps js)))
       ==> (z = lh_star k ==> lh_leval r (lh_lsub (lh_actuals us) (lh_height a)) = 0) /\
           ?ys. lh_telescope_values k w r d t ys /\ lh_projects k w f z 0 ys`;
  lh_check "LH_FIELD_MOVE" LH_FIELD_MOVE
    `!k:num->A->bool w r cap p g f x h i a b.
       oc_sizes k /\ lh_premises k w r (lh_residual k w r) p /\
       p (lh_field g f x h i (lh_pi_tm a b)) /\
       (~lh_uses 0 b \/ lh_legal r cap p g f x h i a)
       ==> lh_residual k w r g f x h (SUC i) (lh_plug (lh_proj_tm f i x) b)`;
  lh_check "LH_PUBLIC_FIELDS" LH_PUBLIC_FIELDS
    `!k:num->A->bool w e m r cap.
       oc_sizes k /\ lh_record_cases k w e m r cap /\ lh_projection_table k w e m r cap
       ==> lh_field_contract k w e m r cap (lh_residual k w r)`;
  lh_check "LH_HAS_VALUE" LH_HAS_VALUE
    `!k:num->A->bool w r p q g d x t.
        lh_premises k w r q p /\ lh_has p g x t /\ lh_fits k w r g d
        ==> lh_eval k w r d x IN lh_el k (lh_eval k w r d t)`;
  lh_check "LH_BUILT_SELECT" LH_BUILT_SELECT
    `!k:num->A->bool w e m r cap d f us a c ps xs out i.
       oc_sizes k /\ lh_projection_table k w e m r cap /\ lh_builds k w e m r cap /\
       lh_single e m r cap f us a c /\ LENGTH ps = LENGTH (lh_pars a) /\
       LENGTH xs = LENGTH (lh_fields c) /\
       lh_supplied_prefix k w e m r cap d (lh_cname c) us (APPEND ps xs) out /\ i < LENGTH xs
       ==> let z = lh_call (lh_cname c) us (APPEND ps xs) in
           lh_eval k w r d (lh_proj_tm f i z) = lh_eval k w r d (EL i xs) \/
           (lh_eval k w r d z = lh_star k /\ lh_eval k w r d (lh_proj_tm f i z) = lh_star k)`;
  lh_check "LH_PUBLIC_BETA" LH_PUBLIC_BETA
    `!k:num->A->bool w e m r cap p g x y t.
       oc_sizes k /\ lh_projection_table k w e m r cap /\ lh_builds k w e m r cap /\
       lh_premises k w r (lh_residual k w r) p /\ lh_proj_beta e m r cap p g x y t
       ==> lh_holds k w r g x y t`;
  lh_check "LH_RECORD_READ" LH_RECORD_READ
    `!k:num->A->bool w r d f x l ys.
       oc_sizes k /\ lh_valid k l /\ ALL (lh_valid k) ys /\
       lh_eval k w r d x = lh_node k l ys /\
       (!i z. w (lh_projection f i) [z] = lh_select_field k i z)
       ==> MAP (lh_eval k w r d) (list_of_seq (\i. lh_proj_tm f i x) (LENGTH ys)) = ys`;
  lh_check "LH_REBUILD_VALUE" LH_REBUILD_VALUE
    `!k:num->A->bool w e m r cap d f us a c ps xs x.
       oc_sizes k /\ lh_projection_table k w e m r cap /\ lh_builds k w e m r cap /\
       lh_single e m r cap f us a c /\ lh_indices a = [] /\ LENGTH ps = LENGTH (lh_pars a) /\
       xs = list_of_seq (\i. lh_proj_tm f i x) (LENGTH (lh_fields c)) /\
       lh_supplied_prefix k w e m r cap d (lh_cname c) us (APPEND ps xs) (lh_call f us ps) /\
       lh_eval k w r d x IN lh_el k (lh_eval k w r d (lh_call f us ps))
       ==> lh_eval k w r d x = lh_eval k w r d (lh_call (lh_cname c) us (APPEND ps xs))`;
  lh_check "LH_PUBLIC_ETA" LH_PUBLIC_ETA
    `!k:num->A->bool w e m r cap p q g x y t.
       oc_sizes k /\ lh_projection_table k w e m r cap /\ lh_builds k w e m r cap /\
       lh_unique_single e m r cap /\ lh_premises k w r q p /\ lh_struct_eta e m r cap p g x y t
       ==> lh_holds k w r g x y t`;
  lh_check "LH_OPEN_FIELDS" LH_OPEN_FIELDS
    `!xs ps ls s. MAP (lh_open_many (APPEND ps (APPEND ls xs)) o lh_inst s)
                         (lh_vars (LENGTH xs) 0) = xs`;
  lh_check "LH_OPEN_METHOD" LH_OPEN_METHOD
    `!xs ps ls s vs j. j < LENGTH (lh_rows vs) /\ LENGTH ls = lh_width vs ==>
      lh_open_many (APPEND ps (APPEND ls xs))
         (lh_inst s (lh_select_method vs j (LENGTH xs))) =
      EL (LENGTH (lh_rows vs) - SUC j) (REVERSE ls)`;
  lh_check "LH_OPEN_APPS" LH_OPEN_APPS
    `!xs ys s f. lh_open_many ys (lh_inst s (lh_apps f xs)) =
         lh_apps (lh_open_many ys (lh_inst s f)) (MAP (lh_open_many ys o lh_inst s) xs)`;
  lh_check "LH_EVAL_ROW" LH_EVAL_ROW
    `!k:num->A->bool w r d vs peers n j ps ls xs us.
       j < LENGTH (lh_rows vs) /\ LENGTH ls = lh_width vs /\
       LENGTH (lh_row_shapes vs j) = LENGTH xs ==>
       lh_eval k w r d
         (lh_open_many (APPEND ps (APPEND ls xs))
            (lh_inst (lh_actuals us) (lh_row_body (lh_formals n) vs peers j))) =
       lh_run_args k (lh_eval k w r d (EL (LENGTH (lh_rows vs) - SUC j) (REVERSE ls)))
         (APPEND (MAP (lh_eval k w r d) xs)
           (MAP (lh_eval k w r d) (lh_row_args vs peers n j ps ls xs us)))`;
  lh_check "LH_ARGUMENT_VALUES" LH_ARGUMENT_VALUES
    `!es k:num->A->bool w r p q g d acc xs ys.
       lh_premises k w r q p /\ lh_fits k w r g d /\ lh_arg_eq p g acc es xs ys
       ==> MAP (lh_eval k w r d) xs = MAP (lh_eval k w r d) ys`;
  lh_check "LH_STORED_ROW_VALUE" LH_STORED_ROW_VALUE
    `!k:num->A->bool w e n r cap ps vs v peers j i c l ss rhs d.
       oc_sizes k /\ lh_realization k w e n r cap /\
       lh_row_check e n r cap ps vs v peers j (i,c,l,ss,rhs) /\
       lh_fits k w r (APPEND (lh_shared ps vs v)
          (lh_tren (\a. lh_width vs + a) (lh_fields (lh_row_ctor vs j)))) d
       ==> l = j /\ lh_eval k w r d (lh_row_body (lh_formals n) vs peers j) =
                    lh_eval k w r d rhs`;
  lh_check "LH_PARTIAL_APPLICATION" LH_PARTIAL_APPLICATION
    `!xs k:num->A->bool v d es b f.
       oc_sizes k /\ lh_input_types k v d es b /\
       (!t. t IN lh_samples k v d es ==> f t IN lh_el k (b t)) /\
       lh_partial k v d es xs ==>
       lh_run_args k (lh_curry_inputs k v d es f) xs = lh_suffix k v d es f xs`;
  lh_check "LH_MAJOR_VALUE" LH_MAJOR_VALUE
    `!k:num->A->bool w e m r cap p q g u n l vs peers bodies i us ps ls js j idx
         a c vs' qs xs z z' t.
       oc_sizes k /\ lh_public_operations k w e m r cap /\ lh_premises k w r q p /\
       lh_fits k w r g u /\ lh_peer_at e m r cap n l vs peers bodies i us ps ls js /\
       lh_row_at vs i j idx /\ a = EL i vs /\ c = lh_row_ctor vs j /\
       z' = lh_call (lh_cname c) vs' (APPEND qs xs) /\
       lh_has p g z' t /\ lh_has p g z t /\
       (lh_k_guard vs a c ==> lh_eval k w r u t IN lh_class k 0) /\
       lh_major_mode e m r cap p g vs a c (lh_row_shapes vs j) vs' qs xs z z' t
       ==> lh_eval k w r u z = lh_eval k w r u z'`;
  lh_check "LH_PEER_EQUATION" LH_PEER_EQUATION
    `!k:num->A->bool w r u vs peers n i j ps ls js xs us z z' x y
        v d cs rows owner result node p methods shape f.
       let sys = lh_compact_rules k v d cs rows owner result node in
       let act = lh_run_method k v d rows methods in
       let ans = lh_answer sys p act in
       let ev = lh_eval k w r u in
       lh_methods sys p act /\ lh_compatible sys p act /\
       ev x = ans ((i,MAP ev js),ev z) /\ ev z = ev z' /\
       j < LENGTH (lh_rows vs) /\ LENGTH ls = lh_width vs /\
       LENGTH (lh_row_shapes vs j) = LENGTH xs /\
       y = lh_open_many (APPEND ps (APPEND ls xs))
             (lh_inst (lh_actuals us) (lh_row_body (lh_formals n) vs peers j)) /\
       lh_applicable sys (shape,f) /\ lh_row_number k shape = j /\
       lh_out sys (shape,f) = ((i,MAP ev js),ev z') /\
       methods j = ev (EL (LENGTH (lh_rows vs) - SUC j) (REVERSE ls)) /\
       lh_stored k v d rows shape f F = MAP ev xs /\
       lh_stored k v d rows shape (ans o lh_input_at sys (shape,f)) T =
           MAP ev (lh_row_args vs peers n j ps ls xs us)
       ==> ev x = ev y`;
  lh_check "LH_PUBLIC_IOTA" LH_PUBLIC_IOTA
    `!k:num->A->bool w e m r cap p q g x y t.
       oc_sizes k /\ lh_public_operations k w e m r cap /\ lh_premises k w r q p /\
       lh_iota e m r cap p g x y t ==> lh_holds k w r g x y t`;
  lh_check "LH_PUBLIC_LAWS" LH_PUBLIC_LAWS
    `!k:num->A->bool w e m r cap.
       oc_sizes k /\ lh_public_operations k w e m r cap
       ==> lh_field_contract k w e m r cap (lh_residual k w r) /\
           lh_block_laws k w e m r cap (lh_residual k w r)`;
  lh_check "LH_STABLE_OPERATIONS" LH_STABLE_OPERATIONS
    `!k:num->A->bool w s e m r cap.
       oc_sizes k /\
       (!v. lh_agrees s w v ==> lh_public_operations k v e m r cap /\
              lh_primitive_laws k v e m r cap (lh_residual k v r))
       ==> lh_stable k w s e m r cap`;
  lh_check "LH_DOMAIN_VALUE" LH_DOMAIN_VALUE
    `!k:num->A->bool w exp m r cap q h g c u a b d.
       oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
       lh_compact_domain (lh_derives exp m r cap) q r cap h g c u a b
       ==> lh_eval k w r d a = lh_eval k w r (d o u) b /\
           lh_visible k cap (lh_eval k w r d a)`;
  lh_check "LH_TRACE_INDICES" LH_TRACE_INDICES
    `!es k:num->A->bool w exp m r cap q g c u xs ys js ts d.
       oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
       lh_arg_trace (lh_derives exp m r cap) q g c u xs ys es js ts
       ==> MAP (lh_eval k w r d) js = MAP (lh_eval k w r (d o u)) ts`;
  lh_check "LH_TRACE_PUSH" LH_TRACE_PUSH
    `!d:num->A x u. lh_push x d o lh_rup u = lh_push x (d o u)`;
  lh_check "LH_ENDPOINT_VALUE" LH_ENDPOINT_VALUE
    `!k:num->A->bool w exp m r cap q fs ps g c u i js a ts d.
       oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
       lh_endpoint_trace exp m r cap (lh_derives exp m r cap) q fs ps g c u i js a ts
       ==> lh_eval k w r d a = lh_header_at k w r m fs ps (LENGTH g) i d (d o u) ts`;
  lh_check "LH_TRACE_PRODUCT" LH_TRACE_PRODUCT
    `!bs k:num->A->bool w exp m r cap q fs ps h g c u a i js ds ts d b.
       oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
       lh_input_trace exp m r cap (lh_derives exp m r cap) q fs ps h g c u a bs i js ds ts /\
       (!xs. ALL (lh_valid k) xs /\
              lh_tuple k xs IN lh_samples k (lh_eval k w r) (d o u) ds ==>
        b (lh_tuple k xs) =
          lh_header_at k w r m fs ps (LENGTH g + LENGTH xs) i
            (lh_extend_tuple k d (lh_tuple k xs))
            (lh_extend_tuple k (d o u) (lh_tuple k xs)) ts)
       ==> lh_eval k w r d a = lh_input_product k (lh_eval k w r) (d o u) ds b`;
  lh_check "LH_U4_CAP" LH_U4_CAP
    `!k:num->A->bool w e m r cap p h g c u a b d.
        oc_sizes k /\ lh_realization k w e m r cap /\
        lh_compact_domain p (lh_derives e m r cap) r cap h g c u a b /\
        lh_fits k w r c d
        ==> lh_visible k (SUC cap) (lh_eval k w r d b)`;
  lh_check "LH_INPUT_CAP" LH_INPUT_CAP
    `!bs k:num->A->bool w e e' m r cap p fs ps h g c u a i js ds ts d.
        oc_sizes k /\ lh_realization k w e m r cap /\
        lh_input_trace e' m r cap p (lh_derives e m r cap) fs ps h g c u a bs i js ds ts /\
        lh_fits k w r c d
        ==> lh_bounded k (lh_eval k w r) (SUC cap) d ds`;
  lh_check "LH_FIELD_CAP" LH_FIELD_CAP
    `!zs k:num->A->bool w e e' m r cap p fs ps h g c u i js ss slots ts d.
        oc_sizes k /\ lh_realization k w e m r cap /\
        lh_field_trace e' m r cap p (lh_derives e m r cap) fs ps h g c u i js zs ss slots ts /\
        lh_fits k w r c d
        ==> lh_layout k (lh_eval k w r) (SUC cap) d slots`;
  lh_check "LH_ORDERED_AT" LH_ORDERED_AT
    `!xs:A list ys:B list p. ALL2 p xs ys ==>
       LENGTH xs = LENGTH ys /\ (!j. j < LENGTH xs ==> p (EL j xs) (EL j ys))`;
  lh_check "LH_ORDERED_ROWS" LH_ORDERED_ROWS
    `!k:num->A->bool w e exp m r cap fs ps h vs.
       oc_sizes k /\ lh_realization k w e m r cap /\ lh_positive e exp m r cap fs ps h vs
       ==> ?pick. !i j. i < LENGTH fs /\ j < LENGTH (lh_ctors (EL i fs)) ==>
           let a = EL j (lh_ctors (EL i fs)) in
           lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
             fs ps h ps ps I i (lh_results a) (lh_fields a) (EL j (lh_shapes (EL i vs)))
             (FST (pick i j)) (SND (pick i j)) /\
           (!d. lh_fits k w r ps d ==>
             lh_layout k (lh_eval k w r) (lh_layout_height r cap h) d (FST (pick i j)))`;
  lh_check "LH_ORDERED_PRESENTS" LH_ORDERED_PRESENTS
    `!k:num->A->bool h v d b fs slots.
       (!i. b i IN lh_stage k h) /\
       (!i j. i < LENGTH fs /\ j < LENGTH (lh_ctors (EL i fs)) ==>
              lh_layout k v h d (slots i j))
       ==> lh_presents k h v d b (lh_ordered_table fs slots)`;
  lh_check "LH_DIRECT_CONNECTED" LH_DIRECT_CONNECTED
    `!k:num->A->bool h v d b tab cs rows owner result tag desc.
       lh_direct_ready k h v d b tab cs rows /\ (!q. desc q IN lh_stage k h)
       ==> lh_connected k v d cs rows owner result
             (lh_direct_node k h v d b tab rows owner result tag)
             (lh_direct_header k h v d b tab cs rows owner result tag desc)`;
  lh_check "LH_PRED_CONNECTED" LH_PRED_CONNECTED
    `!k:num->A->bool v d cs rows owner result i.
       oc_sizes k /\ 0 < i /\ (!j. j IN cs ==> lh_layout k v i d (rows j))
       ==> lh_connected k v d cs rows owner result (\s f. lh_star k)
             (lh_pred_header k v d cs rows owner result)`;
  lh_check "LH_DIRECT_CASES" LH_DIRECT_CASES
    `!k:num->A->bool h v d b tab cs rows owner result tag q z.
       z IN lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q <=>
       ?s f. lh_applicable (lh_direct_rules k h v d b tab cs rows owner result tag) (s,f) /\
             q = lh_shape_index k v d owner result s /\
             z = lh_node k (lh_tuple k [b (FST q);lh_sequence k h v d b tab q;
                                       lh_nat k (tag (lh_row_number k s))])
                           (lh_stored k v d rows s f F)`;
  lh_check "LH_COMPACT_INDUCTION" LH_COMPACT_INDUCTION
    `!k:num->A->bool v d cs rows owner result n p.
       (!s f. lh_applicable (lh_compact_rules k v d cs rows owner result n) (s,f) /\
              (!x. x IN lh_shape_ports k v d rows s ==> p (lh_shape_target k v d rows s x) (f x))
              ==> p (lh_shape_index k v d owner result s) (n s f))
       ==> !q z. z IN lh_fiber (lh_compact_rules k v d cs rows owner result n) q ==> p q z`;
  lh_check "LH_COMPLETE_PEER" LH_COMPLETE_PEER
    `!k:num->A->bool v d es b f xs.
       oc_sizes k /\ lh_input_types k v d es b /\
       (!t. t IN lh_samples k v d es ==> f t IN lh_el k (b t)) /\
       lh_tuple k xs IN lh_samples k v d es /\ LENGTH xs = LENGTH es /\ ALL (lh_valid k) xs
       ==> lh_run_args k (lh_curry_inputs k v d es f) xs = f (lh_tuple k xs)`;
  lh_check "LH_WALK_STEP" LH_WALK_STEP
    `!k:num->A->bool w r d a zs ys.
       (?u. lh_walk_fields k w r d (CONS (lh_assume a) zs) ys u) <=>
        ~(ys = []) /\ HD ys IN lh_el k (lh_eval k w r d a) /\
        (?u. lh_walk_fields k w r (lh_push (HD ys) d) zs (TL ys) u)`;
  lh_check "LH_PUSH_OMIT" LH_PUSH_OMIT
    `!x:A d u:num->num. lh_push x d o (SUC o u) = d o u`;
  lh_check "LH_WRITTEN_ROW" LH_WRITTEN_ROW
    `!zs k:num->A->bool w exp m r cap q fs ps h g c u i js ss slots ts d j x b ys.
       oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
       lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps h g c u i js zs ss slots ts /\
       lh_wired k (lh_eval k w r) (d o u) slots j x b /\
       lh_aligned k w r m fs ps (LENGTH g) d (d o u) slots j x b
       ==> (lh_actual_fields k (lh_eval k w r) (d o u) slots j x b ys <=>
            lh_match_given k slots x ys /\ ?e. lh_walk_fields k w r d zs ys e)`;
  lh_check "LH_WRITTEN_INDICES" LH_WRITTEN_INDICES
    `!zs k:num->A->bool w exp m r cap q fs ps h g c u i js ss slots ts d ys e.
       oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
       lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps h g c u i js zs ss slots ts /\
       lh_walk_fields k w r d zs ys e
       ==> ?xs. lh_field_tuple k slots ys = lh_tuple k xs /\ ALL (lh_valid k) xs /\
         MAP (lh_eval k w r e) js =
         MAP (lh_eval k w r (lh_extend_tuple k (d o u) (lh_tuple k xs))) ts`;
  lh_check "LH_MATCH_TUPLE" LH_MATCH_TUPLE
    `!slots k:num->A->bool v d j x b ys.
       lh_wired k v d slots j x b /\ lh_match_given k slots x ys
       ==> lh_field_tuple k slots ys = x`;
  lh_check "LH_WRITTEN_INSTANCE" LH_WRITTEN_INSTANCE
    `!k:num->A->bool w exp m r cap q fs ps h g c u i js zs ss slots ts d j x b ys.
       oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
       lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps h g c u i js zs ss slots ts /\
       lh_wired k (lh_eval k w r) (d o u) slots j x b /\
       lh_aligned k w r m fs ps (LENGTH g) d (d o u) slots j x b /\
       lh_actual_fields k (lh_eval k w r) (d o u) slots j x b ys
       ==> ?e. lh_walk_fields k w r d zs ys e /\
               lh_field_tuple k slots ys = x /\
               lh_index_at (lh_eval k w r) e i js =
               lh_index_at (lh_eval k w r) (lh_extend_tuple k (d o u) x) i ts`;
  lh_check "LH_DATA_METHODS" LH_DATA_METHODS
    `!k:num->A->bool h v d b tab cs rows owner result tag p m.
       lh_direct_ready k h v d b tab cs rows /\
       (!i j. i IN cs /\ j IN cs /\ owner i = owner j /\ tag i = tag j ==> i = j)
       ==> lh_compatible (lh_direct_rules k h v d b tab cs rows owner result tag)
                         p (lh_run_method k v d rows m)`;
  lh_check "LH_PAIR_SOURCE_ROWS" LH_PAIR_SOURCE_ROWS
    `!f g a b c t r s.
       let vs = lh_direct_pair f g a b c t in
       lh_rows vs = [(0,0);(0,1);(1,0)] /\
       lh_row_body [] vs [r;s] 1 =
         lh_apps (lh_var 2) [lh_var 0;lh_call s []
          [lh_var 5;lh_var 4;lh_var 3;lh_var 2;lh_var 1;lh_numeral 1;lh_var 0]] /\
       lh_row_body [] vs [r;s] 2 =
         lh_apps (lh_var 1) [lh_var 0;lh_call r []
          [lh_var 5;lh_var 4;lh_var 3;lh_var 2;lh_var 1;lh_numeral 0;lh_var 0]]`;
  lh_check "LH_SPECIAL_SOURCE_ROW" LH_SPECIAL_SOURCE_ROW
    `!f c t peer.
       lh_row_body [] [lh_special_pair f c t] [peer] 0 =
         lh_apps (lh_var 1) [lh_var 0;lh_call peer []
           [lh_var 3;lh_var 2;lh_var 1;lh_var 0]]`;
  lh_check "LH_SPECIAL_MAJOR" LH_SPECIAL_MAJOR
    `!f c t e m r cap p g us qs xs z z' carrier.
       let a = lh_special_pair f c t in
       lh_major_mode e m r cap p g [a] a (lh_row_ctor [a] 0) (lh_row_shapes [a] 0)
         us qs xs z z' carrier <=> z = z'`;
  lh_check "LH_TOKEN_INDEX" LH_TOKEN_INDEX
    `!e m r cap f c a.
        lh_large_elim e m r cap [lh_token_shape f c a (lh_var 0)] lh_zero`;
  lh_check "LH_HIDDEN_INDEX" LH_HIDDEN_INDEX
    `!e m r cap f c a succ.
        lh_large_elim e m r cap
          [lh_token_shape f c a (lh_apply (lh_const_tm succ []) (lh_var 0))] lh_zero
        <=> lh_proof_field e m r cap [] a`;
  lh_check "LH_EMPTY_SOURCE" LH_EMPTY_SOURCE
    `!e m r cap f ix.
        lh_large_elim e m r cap [lh_fam f [] ix lh_zero []] lh_zero`;
  lh_check "LH_EMPTY_DIRECT" LH_EMPTY_DIRECT
    `!k:num->A->bool h v d b tab rows owner result tag desc q.
       lh_direct_ready k h v d b tab ({}:num->bool) rows /\ desc q IN lh_stage k h
       ==> lh_el k (lh_direct_header k h v d b tab {} rows owner result tag desc q) = {}`;
  lh_check "LH_DEPENDENT_RECORD" LH_DEPENDENT_RECORD
    `!k:num->A->bool w r d f us l.
       oc_sizes k /\ lh_valid k l ==>
       let t = lh_pi_tm (lh_sort_tm lh_zero) (lh_pi_tm (lh_var 0) (lh_call f us [])) in
       let z = lh_node k l [lh_top k;lh_star k] in
       lh_telescope_values k w r d t [lh_top k;lh_star k] /\
       lh_select_field k 0 z = lh_top k /\ lh_select_field k 1 z = lh_star k /\
       lh_select_field k 1 z IN lh_el k (lh_select_field k 0 z) /\
       z = lh_node k l [lh_select_field k 0 z;lh_select_field k 1 z]`;
  lh_check "LH_DEPENDENT_TRAVERSE" LH_DEPENDENT_TRAVERSE
    `!e m r cap p g f x h a.
       p (lh_field g f x h 0 (lh_pi_tm a (lh_var 0))) /\
       lh_legal r cap p g f x h 0 a /\ lh_has p g (lh_proj_tm f 0 x) a
       ==> lh_traverse e m r cap p g f x h 1 (lh_proj_tm f 0 x)`;
  lh_check "LH_SIMPLE_INTRO" LH_SIMPLE_INTRO
    `!k:num->A->bool v d cs rows owner result n j f.
       oc_sizes k /\ j IN cs /\ lh_tuple k [] IN lh_choices k v d (rows j) /\
       (!x. x IN lh_ports k v d (rows j) 0 (lh_tuple k []) ==>
        f x IN lh_fiber (lh_compact_rules k v d cs rows owner result n)
                         (lh_port_target k v d (rows j) 0 (lh_tuple k []) x))
       ==> n (lh_pair k (lh_nat k j) (lh_tuple k [])) f IN
           lh_fiber (lh_compact_rules k v d cs rows owner result n)
                    (lh_index_at v d (owner j) (result j))`;
  lh_check "LH_SIMPLE_CHILD" LH_SIMPLE_CHILD
    `!k:num->A->bool v d cs rows owner result n j i ts z.
       oc_sizes k /\ j IN cs /\ rows j = [lh_branch i [] ts] /\
       z IN lh_fiber (lh_compact_rules k v d cs rows owner result n) (lh_index_at v d i ts)
       ==> n (lh_pair k (lh_nat k j) (lh_tuple k [])) (\x. z) IN
           lh_fiber (lh_compact_rules k v d cs rows owner result n)
                    (lh_index_at v d (owner j) (result j))`;
  lh_check "LH_PAIR_GENERATES" LH_PAIR_GENERATES
    `!k:num->A->bool v d rows owner result n.
       oc_sizes k /\ rows 0 = [] /\ rows 1 = [lh_branch 1 [] [lh_numeral 1]] /\
       rows 2 = [lh_branch 0 [] [lh_numeral 0]] /\
       owner 0 = 0 /\ owner 1 = 0 /\ owner 2 = 1 /\
       result 0 = [lh_numeral 0] /\ result 1 = [lh_numeral 2] /\ result 2 = [lh_numeral 1]
       ==> let sys = lh_compact_rules k v d {0,1,2} rows owner result n in
           let shape = \j. lh_pair k (lh_nat k j) (lh_tuple k []) in
           let a = n (shape 0) (\x. lh_star k) in
           let b = n (shape 2) (\x. a) in
           let c = n (shape 1) (\x. b) in
           a IN lh_fiber sys (0,[v d (lh_numeral 0)]) /\
           b IN lh_fiber sys (1,[v d (lh_numeral 1)]) /\
           c IN lh_fiber sys (0,[v d (lh_numeral 2)])`;
  lh_check "LH_PAIR_DIRECT" LH_PAIR_DIRECT
    `!k:num->A->bool h v d b tab f g x y z t.
      oc_sizes k ==>
      let vs = lh_direct_pair f g x y z t in
      let owner = \j. FST (EL j (lh_rows vs)) in
      let tag = \j. SND (EL j (lh_rows vs)) in
      let result = \j. lh_results (lh_row_ctor vs j) in
      let sys = lh_direct_rules k h v d b tab {0,1,2} lh_pair_slots owner result tag in
      ?a c e. a IN lh_fiber sys (0,[v d (lh_numeral 0)]) /\
              c IN lh_fiber sys (1,[v d (lh_numeral 1)]) /\
              e IN lh_fiber sys (0,[v d (lh_numeral 2)])`;
  lh_check "LH_DIRECT_ONE_FIELD" LH_DIRECT_ONE_FIELD
    `!k:num->A->bool v d i ts x f.
      lh_assemble k v d [lh_branch i [] ts] 0 x f F =
        [f (lh_pair k (lh_nat k 0) (lh_tuple k []))] /\
      lh_assemble k v d [lh_branch i [] ts] 0 x f T =
        [f (lh_pair k (lh_nat k 0) (lh_tuple k []))]`;
  lh_check "LH_SPECIAL_COMPUTES" LH_SPECIAL_COMPUTES
    `!k:num->A->bool v d rows owner result n p m s f j i ts.
       let sys = lh_compact_rules k v d {j} rows owner result n in
       let act = lh_run_method k v d rows m in
       let ans = lh_answer sys p act in
       let port = lh_pair k (lh_nat k 0) (lh_tuple k []) in
       lh_methods sys p act /\ lh_compatible sys p act /\ lh_applicable sys (s,f) /\
       lh_row_number k s = j /\ rows j = [lh_branch i [] ts]
       ==> ans (lh_out sys (s,f)) =
           lh_app k (lh_app k (m j) (f port)) (ans (lh_input_at sys (s,f) port))`;;
