(* Every theorem returned by the stage, including datatype packages. *)
let () =
  let results =
    [LH_SECTION_DROP; LH_TO_PROP; LH_TO_PROP_DROP; LH_CATALOGUE; LH_COMPLETION_DROP;
     LH_UNDER; LH_SKIP; LH_SKIP_BIND; LH_SKIP_EQ; LH_UNDER_SKIP; LH_SKIP_ZERO; LH_WEAKEN_STEP;
     LH_UNDER_WEAKEN; LH_WEAKEN_EQ; LH_WEAKEN_APPLICATION; LH_WEAKEN_CONST;
     LH_TEST_ARG; LH_GOOD_ARGS; LH_COMPLETION_AGREE; LH_TEST_CONG; LH_GOOD_EXISTS;
     LH_TEST_WEAKEN; LH_TEST_AT; LH_TEST_ROOT; LH_TEST_FEED; LH_TEST_APP;
     LH_APPS_RENAME; LH_PREFIX_HEAD; LH_TEST_OTHER; LH_TEST_LIFT; LH_TEST_VARS;
     LH_ARGUMENT_FORM; LH_FROM_ARGS; LH_SUPPLIED_GOOD; LH_ARG_ANY; LH_UNDER_ROOT;
     LH_TRUTH_RULES; LH_TRUTH_GENERATED; LH_COPY_MASK; LH_PRED_F; LH_PRED_G; LH_PRED_JOINT;
     LH_PRED_LEAST; LH_NEEDS; LH_MIX; LH_MIX_AT; LH_PRED_G_CASES;
     LH_RULE_TRANSFER; LH_PUBLIC_CLOSED; LH_LEAST_PUBLIC; LH_TRUTH_FIELDS; LH_FILLED;
     LH_TRUTH_PREMISES; LH_PUBLIC_INTROS;
     LH_CHILD_TRACE; LH_TRACE_SOURCE;
     LH_MEMBER_GOOD; LH_MEMBER_EMPTY; LH_PRIOR_INPUTS; LH_MATCHES; LH_ALL_MATCHES;
     LH_CHILD_ORIGIN; LH_REPLAY_ORIGINS; LH_TRACED_ORIGINS;
     LH_ORIGIN_INCLUSION; LH_ORIGIN_INDUCTION;
     LH_CHILD_INCLUSION; LH_REPLAY_RULES; LH_EARLIER_INDUCTION;
     LH_PRIOR_BLOCKS; LH_NO_BARE_COPY; LH_TEST_SYMBOL; LH_FEED_GOOD; LH_VARIABLES_GOOD;
     LH_MEMBER_PRIOR; LH_DECLARATION_STEP; LH_DECLARATIONS_GOOD;
     LH_COPY_DATA; LH_PUBLIC_LEAST; LH_PREDICATE_COMPARISON; LH_PUBLIC_BEKIC;
     LH_RESTORE_PREDICATES; LH_RESTORED_INDUCTION;
     LH_REPLAY_FILLED; LH_PREDICATE_HEADERS;
     LH_TO_PROP_TAIL; LH_TO_PROP_RESULT; LH_CATALOGUE_TYPED; LH_PUBLIC_TRUTH;
     LH_PUBLIC_TRUTH_CODE; LH_PUBLIC_COPY_DATA; LH_PUBLIC_PREDICATE_CODE;
     LH_LIVE_VAC; LH_NO_CAPTURE; LH_WRAP_SUPPLIED; LH_WRAP_PREMISE; LH_BOTH_POSITIONS;
     LH_PLACE_INDUCT; LH_PLACE_RECURSION; LH_SIX; LH_SIX_SUBSET; LH_FIRST_MUTUAL;
     LH_FIRST_LEAST; LH_SECOND_MUTUAL; LH_SECOND_LEAST; LH_WRAP_RULE; LH_WRAP_LEAST;
     LH_SEPARATE; LH_FIVE; LH_FIVE_LEAST; LH_WRAP_SHARED; LH_WRAP_WRONG; LH_FULL_SIX;
     LH_SIX_LEAST; LH_SHARED_PREDICATE; LH_NONLEAST_SIX] in
  if List.length results <> 116 || List.length (List.sort_uniq compare results) <> 116
  then failwith "Stage 12 inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 12 result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_SECTION_DROP" LH_SECTION_DROP
    `!k:num->A->bool i j a b z x.
       oc_sizes k /\ lh_typed k i j a b /\ z IN lh_el k (lh_pi k a b) /\
       x IN lh_el k a /\ ~(lh_app k z x = lh_star k)
       ==> ~(z = lh_star k) /\ TC (lh_mem k) x z /\
           TC (lh_mem k) (lh_app k z x) z`;
  lh_check "LH_TO_PROP_DROP" LH_TO_PROP_DROP
    `!xs k:num->A->bool z.
       oc_sizes k /\ lh_to_prop k z xs ==>
       ~(z = lh_star k) /\ ALL (\x. TC (lh_mem k) x z) xs`;
  lh_check "LH_COMPLETION_DROP" LH_COMPLETION_DROP
    `!k:num->A->bool E c prefix D a t xs.
       oc_sizes k /\ lh_catalogue k E c prefix D /\ c a /\
       lh_apps t xs = prefix a /\ ~(D a = {})
       ==> ALL (\u. TC (lh_mem k) (E u) (E t)) xs`;
  lh_check "LH_SKIP_BIND" LH_SKIP_BIND
    `!n r. lh_skip n r ==> lh_skip (SUC n) (lh_rup r)`;
  lh_check "LH_SKIP_EQ" LH_SKIP_EQ
    `!n r t z. lh_skip n r ==>
       (lh_rename r t = lh_weaken (SUC n) z <=> t = lh_weaken n z)`;
  lh_check "LH_UNDER_SKIP" LH_UNDER_SKIP
    `!t n r z. lh_skip n r ==>
       (lh_under (SUC n) (lh_rename r t) z <=> lh_under n t z)`;
  lh_check "LH_SKIP_ZERO" LH_SKIP_ZERO
    `lh_skip 0 SUC`;
  lh_check "LH_WEAKEN_STEP" LH_WEAKEN_STEP
    `!n t. lh_weaken (SUC n) t = lh_rename SUC (lh_weaken n t)`;
  lh_check "LH_UNDER_WEAKEN" LH_UNDER_WEAKEN
    `!n t z. lh_under n (lh_weaken n t) z <=> lh_under 0 t z`;
  lh_check "LH_WEAKEN_EQ" LH_WEAKEN_EQ
    `!n t z. lh_weaken n t = lh_weaken n z <=> t = z`;
  lh_check "LH_WEAKEN_APPLICATION" LH_WEAKEN_APPLICATION
    `!t n f x. lh_apply f x = lh_weaken n t <=>
        ?a b. t = lh_apply a b /\ f = lh_weaken n a /\ x = lh_weaken n b`;
  lh_check "LH_WEAKEN_CONST" LH_WEAKEN_CONST
    `!t n f us. lh_const_tm f us = lh_weaken n t <=> t = lh_const_tm f us`;
  lh_check "LH_COMPLETION_AGREE" LH_COMPLETION_AGREE
    `!k:num->A->bool E c prefix D t f g a xs.
       oc_sizes k /\ lh_catalogue k E c prefix D /\
       (!u. TC (lh_mem k) (E u) (E t) ==> (f u <=> g u)) /\
       c a /\ lh_apps t xs = prefix a /\ ~(D a = {})
       ==> (ALL f xs <=> ALL g xs)`;
  lh_check "LH_TEST_CONG" LH_TEST_CONG
    `!c prefix D:num->A list->bool M f g t.
       (!a xs. c a /\ lh_apps t xs = prefix a /\ ~(D a = {}) ==> (ALL f xs <=> ALL g xs))
       ==> (lh_test_arg c prefix D M f 0 t <=> lh_test_arg c prefix D M g 0 t)`;
  lh_check "LH_GOOD_EXISTS" LH_GOOD_EXISTS
    `!k:num->A->bool E c prefix D M.
       oc_sizes k /\ lh_catalogue k E c prefix D ==> ?g. lh_good_args c prefix D M g`;
  lh_check "LH_TEST_WEAKEN" LH_TEST_WEAKEN
    `!n t c prefix D:num->A list->bool M g.
       lh_test_arg c prefix D M g n (lh_weaken n t) <=>
       lh_test_arg c prefix D M g 0 t`;
  lh_check "LH_TEST_AT" LH_TEST_AT
    `!c prefix D:num->A list->bool M g n t.
       lh_good_args c prefix D M g ==>
       (lh_test_arg c prefix D M g n (lh_weaken n t) <=> g t)`;
  lh_check "LH_TEST_ROOT" LH_TEST_ROOT
    `!c prefix D:num->A list->bool M g n t a.
       lh_test_arg c prefix D M g n t /\ c a /\ lh_under n t (prefix a) ==> M a`;
  lh_check "LH_TEST_FEED" LH_TEST_FEED
    `!c prefix D:num->A list->bool M g n f x a u v xs.
       lh_good_args c prefix D M g /\ (!j. c j /\ D j = {} ==> M j) /\
       lh_test_arg c prefix D M g n f /\ lh_test_arg c prefix D M g n x /\
       c a /\ f = lh_weaken n u /\ x = lh_weaken n v /\
       lh_apps (lh_apply u v) xs = prefix a /\ ALL g xs ==> M a`;
  lh_check "LH_TEST_APP" LH_TEST_APP
    `!c prefix D:num->A list->bool M g n f x.
       lh_good_args c prefix D M g /\ (!j. c j /\ D j = {} ==> M j) /\
       lh_test_arg c prefix D M g n f /\ lh_test_arg c prefix D M g n x
       ==> lh_test_arg c prefix D M g n (lh_apply f x)`;
  lh_check "LH_APPS_RENAME" LH_APPS_RENAME
    `!xs r f. lh_rename r (lh_apps f xs) =
        lh_apps (lh_rename r f) (MAP (lh_rename r) xs)`;
  lh_check "LH_PREFIX_HEAD" LH_PREFIX_HEAD
    `!k:num->A->bool E c prefix D a f xs n.
       lh_catalogue k E c prefix D /\ c a /\ lh_apps f xs = prefix a
       ==> ?j us. FST (lh_tip (lh_weaken n f) []) = lh_const_tm j us`;
  lh_check "LH_TEST_OTHER" LH_TEST_OTHER
    `!k:num->A->bool E c prefix D M g n t.
       lh_catalogue k E c prefix D /\
       (!j us. ~(FST (lh_tip t []) = lh_const_tm j us)) /\
       (!a. c a /\ lh_under n t (prefix a) /\ ~(t = lh_weaken n (prefix a)) ==> M a)
       ==> lh_test_arg c prefix D M g n t`;
  lh_check "LH_TEST_LIFT" LH_TEST_LIFT
    `!c prefix D:num->A list->bool M g n t.
       lh_test_arg c prefix D M g (SUC n) (lh_rename SUC t) <=>
       lh_test_arg c prefix D M g n t`;
  lh_check "LH_TEST_VARS" LH_TEST_VARS
    `!k:num->A->bool E c prefix D M g s n.
       lh_catalogue k E c prefix D /\ lh_good_args c prefix D M g /\ (!i. g (s i))
       ==> !i. lh_test_arg c prefix D M g n (ITER n lh_lift s i)`;
  lh_check "LH_ARGUMENT_FORM" LH_ARGUMENT_FORM
    `!t k:num->A->bool E c prefix D M g names s n.
       lh_catalogue k E c prefix D /\ lh_good_args c prefix D M g /\
       (!a. c a /\ D a = {} ==> M a) /\ (!i. g (s i)) /\
       (!j us. ~MEM j names ==> g (lh_const_tm j us)) /\ lh_absent names t
       ==> lh_test_arg c prefix D M g n (lh_sub (ITER n lh_lift s) t)`;
  lh_check "LH_SUPPLIED_GOOD" LH_SUPPLIED_GOOD
    `!k:num->A->bool E c prefix D M g names s a.
       lh_catalogue k E c prefix D /\ lh_good_args c prefix D M g /\
       (!j. c j /\ D j = {} ==> M j) /\ (!i. g (s i)) /\
       (!j us. ~MEM j names ==> g (lh_const_tm j us)) /\
       c a /\ lh_from_args names s (prefix a) ==> M a`;
  lh_check "LH_ARG_ANY" LH_ARG_ANY
    `!k:num->A->bool E c prefix D M g.
       lh_catalogue k E c prefix D /\ lh_good_args c prefix D M g /\
       (!a. c a /\ D a = {} ==> M a) /\ (!j us. g (lh_const_tm j us))
       ==> !t. g t`;
  lh_check "LH_UNDER_ROOT" LH_UNDER_ROOT
    `!t. lh_under 0 t t`;
  lh_check "LH_TRUTH_GENERATED" LH_TRUTH_GENERATED
    `!k:num->A->bool v d cs rows owner result q.
       q IN lh_generated (lh_truth_rules k v d cs rows owner result) <=>
       lh_star k IN lh_fiber (lh_pred_rules k v d cs rows owner result) q`;
  lh_check "LH_PRED_JOINT" LH_PRED_JOINT
    `!s:(num,A,A list,A)lh_system c. lh_joint (lh_pred_f s c) (lh_pred_g s c)`;
  lh_check "LH_PRED_LEAST" LH_PRED_LEAST
    `!s:(num,A,A list,A)lh_system c.
       lh_least_pair (lh_pred_f s c) (lh_pred_g s c)
         (lh_generated s DIFF lh_copy_mask c) (lh_generated s INTER lh_copy_mask c)`;
  lh_check "LH_MIX_AT" LH_MIX_AT
    `!c X Y q:num#A list.
       q IN lh_mix c X Y <=> if c (FST q) then q IN Y else q IN X`;
  lh_check "LH_PRED_G_CASES" LH_PRED_G_CASES
    `!s:(num,A,A list,A)lh_system c X Y q.
       q IN lh_pred_g s c X Y <=>
       c (FST q) /\ ?w. lh_enabled s w /\ q = lh_out s w /\ lh_needs s w (lh_mix c X Y)`;
  lh_check "LH_RULE_TRANSFER" LH_RULE_TRANSFER
    `!s:(num,A,A list,A)lh_system c X P w.
       lh_enabled s w /\ c (FST (lh_out s w)) /\ lh_needs s w (lh_mix c X P) /\
       (!p. p IN lh_positions s w /\ c (FST (lh_input_at s w p))
          ==> lh_input_at s w p IN lh_lfp (lh_pred_g s c X))
       ==> lh_out s w IN lh_lfp (lh_pred_g s c X)`;
  lh_check "LH_LEAST_PUBLIC" LH_LEAST_PUBLIC
    `!s:(num,A,A list,A)lh_system c X P.
       lh_public_closed s c X P ==> lh_lfp (lh_pred_g s c X) SUBSET P`;
  lh_check "LH_TRUTH_FIELDS" LH_TRUTH_FIELDS
    `!k:num->A->bool v d cs rows owner result h s Z.
       oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
       s IN lh_shape_set k v d cs rows /\
       lh_needs (lh_truth_rules k v d cs rows owner result) s Z ==>
       ?ys. lh_actual_fields k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s))
         (\p. lh_prp k (lh_shape_target k v d rows s p IN Z)) ys /\
         lh_field_tuple k (rows (lh_row_number k s)) ys = SND (lh_unpair k s)`;
  lh_check "LH_TRUTH_PREMISES" LH_TRUTH_PREMISES
    `!k:num->A->bool v d cs rows owner result h s Z.
       oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
       s IN lh_shape_set k v d cs rows ==>
       (lh_needs (lh_truth_rules k v d cs rows owner result) s Z <=> lh_filled k v d rows s Z)`;
  lh_check "LH_PUBLIC_INTROS" LH_PUBLIC_INTROS
    `!k:num->A->bool v d cs rows owner result h c X P.
       oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
       (!s. s IN lh_shape_set k v d cs rows /\ c (FST (lh_shape_index k v d owner result s)) /\
            lh_filled k v d rows s (lh_mix c X P)
            ==> lh_shape_index k v d owner result s IN P)
       ==> lh_public_closed (lh_truth_rules k v d cs rows owner result) c X P`;
  lh_check "LH_TRACE_SOURCE" LH_TRACE_SOURCE
    `!k:num->A->bool names s W R z js.
       lh_child_trace k names s W R z js ==>
       lh_from_args names s z \/ ?i. z = lh_sub s (W i) /\ (i,js) IN R`;
  lh_check "LH_MEMBER_EMPTY" LH_MEMBER_EMPTY
    `!D:num->A list->bool P L a. D a = {} ==> lh_member_good D P L a`;
  lh_check "LH_ALL_MATCHES" LH_ALL_MATCHES
    `!old:(num,A,A list,A)lh_system w c prefix s W L.
       (!p. p IN lh_positions old w ==> lh_matches c prefix s W L (lh_input_at old w p))
       ==> !i js b. (i,js) IN lh_prior_inputs old w /\ c b /\ prefix b = lh_sub s (W i)
                    ==> (b,js) IN L`;
  lh_check "LH_TRACED_ORIGINS" LH_TRACED_ORIGINS
    `!k:num->A->bool sys c X P prefix names s W old.
    lh_replay_rules k sys c X P prefix names s W old
    ==> lh_replay_origins sys c X P prefix names s W old`;
  lh_check "LH_ORIGIN_INCLUSION" LH_ORIGIN_INCLUSION
    `!c (D:num->A list->bool) prefix P L names s W R.
    (!q. q IN P ==> SND q IN D (FST q)) /\
    (!b. c b /\ lh_from_args names s (prefix b) ==> lh_member_good D P L b) /\
    (!i js b. (i,js) IN R /\ c b /\ prefix b = lh_sub s (W i) ==> (b,js) IN L)
    ==> !q. c (FST q) /\ q IN P /\
            lh_child_origin names s W R (prefix (FST q)) (SND q) ==> q IN L`;
  lh_check "LH_ORIGIN_INDUCTION" LH_ORIGIN_INDUCTION
    `!(sys:(num,A,A list,A)lh_system) c D X P prefix names s W old.
    (!q. q IN P ==> SND q IN D (FST q)) /\
    (!b. c b /\ lh_from_args names s (prefix b)
         ==> lh_member_good D P (lh_lfp (lh_pred_g sys c X)) b) /\
    lh_replay_origins sys c X P prefix names s W old
    ==> !q. q IN lh_generated old ==> lh_matches c prefix s W (lh_lfp (lh_pred_g sys c X)) q`;
  lh_check "LH_CHILD_INCLUSION" LH_CHILD_INCLUSION
    `!k:num->A->bool c D prefix P L names s W R.
       (!q. q IN P ==> SND q IN D (FST q)) /\
       (!b. c b /\ lh_from_args names s (prefix b) ==> lh_member_good D P L b) /\
       (!i js b. (i,js) IN R /\ c b /\ prefix b = lh_sub s (W i) ==> (b,js) IN L)
       ==> !q. c (FST q) /\ q IN P /\
               lh_child_trace k names s W R (prefix (FST q)) (SND q) ==> q IN L`;
  lh_check "LH_EARLIER_INDUCTION" LH_EARLIER_INDUCTION
    `!k:num->A->bool sys c D X P prefix names s W old.
       (!q. q IN P ==> SND q IN D (FST q)) /\
       (!b. c b /\ lh_from_args names s (prefix b)
            ==> lh_member_good D P (lh_lfp (lh_pred_g sys c X)) b) /\
       lh_replay_rules k sys c X P prefix names s W old
       ==> !q. q IN lh_generated old ==> lh_matches c prefix s W (lh_lfp (lh_pred_g sys c X)) q`;
  lh_check "LH_NO_BARE_COPY" LH_NO_BARE_COPY
    `!k:num->A->bool E c prefix D a f us.
       lh_catalogue k E c prefix D /\ c a ==> ~(lh_const_tm f us = prefix a)`;
  lh_check "LH_TEST_SYMBOL" LH_TEST_SYMBOL
    `!k:num->A->bool E c prefix D M g j us.
       lh_catalogue k E c prefix D /\ lh_good_args c prefix D M g /\
       (!xs a. c a /\ lh_call j us xs = prefix a /\ ~(D a = {}) /\ ALL g xs ==> M a)
       ==> g (lh_const_tm j us)`;
  lh_check "LH_FEED_GOOD" LH_FEED_GOOD
    `!xs g s. ALL g xs /\ (!i. g (s i)) ==> !i. g (lh_feed s xs i)`;
  lh_check "LH_VARIABLES_GOOD" LH_VARIABLES_GOOD
    `!k:num->A->bool E c prefix D M g.
       lh_catalogue k E c prefix D /\ lh_good_args c prefix D M g
       ==> !i. g (lh_var i)`;
  lh_check "LH_MEMBER_PRIOR" LH_MEMBER_PRIOR
    `!(sys:(num,A,A list,A)lh_system) c D X P prefix names s W old i a.
       (!q. q IN P ==> SND q IN D (FST q)) /\
       (!b. c b /\ lh_from_args names s (prefix b)
            ==> lh_member_good D P (lh_lfp (lh_pred_g sys c X)) b) /\
       lh_replay_origins sys c X P prefix names s W old /\
       c a /\ prefix a = lh_sub s (W i) /\
       (!js. js IN D a /\ (a,js) IN P ==> (i,js) IN lh_generated old)
       ==> lh_member_good D P (lh_lfp (lh_pred_g sys c X)) a`;
  lh_check "LH_DECLARATION_STEP" LH_DECLARATION_STEP
    `!k:num->A->bool E sys c D X P prefix rank g j.
       lh_catalogue k E c prefix D /\ (!q. q IN P ==> SND q IN D (FST q)) /\
       lh_prior_blocks sys c D X P prefix rank /\
       lh_good_args c prefix D (lh_member_good D P (lh_lfp (lh_pred_g sys c X))) g /\
       (!f. rank f < rank j ==> !us. g (lh_const_tm f us))
       ==> !us. g (lh_const_tm j us)`;
  lh_check "LH_DECLARATIONS_GOOD" LH_DECLARATIONS_GOOD
    `!k:num->A->bool E sys c D X P prefix rank g.
       lh_catalogue k E c prefix D /\ (!q. q IN P ==> SND q IN D (FST q)) /\
       lh_prior_blocks sys c D X P prefix rank /\
       lh_good_args c prefix D (lh_member_good D P (lh_lfp (lh_pred_g sys c X))) g
       ==> !j us. g (lh_const_tm j us)`;
  lh_check "LH_PUBLIC_LEAST" LH_PUBLIC_LEAST
    `!k:num->A->bool sys c X P.
       oc_sizes k /\ lh_copy_data k sys c X P ==>
       P SUBSET lh_lfp (lh_pred_g sys c X)`;
  lh_check "LH_PREDICATE_COMPARISON" LH_PREDICATE_COMPARISON
    `!k:num->A->bool sys c X P.
       oc_sizes k /\ lh_public_closed sys c X P /\ lh_copy_data k sys c X P
       ==> P = lh_lfp (lh_pred_g sys c X)`;
  lh_check "LH_PUBLIC_BEKIC" LH_PUBLIC_BEKIC
    `!sys:(num,A,A list,A)lh_system c P H.
       (!X. P X = lh_lfp (lh_pred_g sys c X)) /\
       (!X. H X = lh_pred_f sys c X (P X)) ==>
       (!X Y. X SUBSET Y ==> P X SUBSET P Y) /\
       lh_generated sys DIFF lh_copy_mask c = lh_lfp H /\
       lh_generated sys INTER lh_copy_mask c = P (lh_lfp H) /\
       lh_generated sys = lh_mix c (lh_lfp H) (P (lh_lfp H))`;
  lh_check "LH_RESTORE_PREDICATES" LH_RESTORE_PREDICATES
    `!k:num->A->bool sys c P H.
       oc_sizes k /\
       (!X. lh_public_closed sys c X (P X) /\ lh_copy_data k sys c X (P X)) /\
       (!X. H X = lh_pred_f sys c X (P X))
       ==> (!X. P X = lh_lfp (lh_pred_g sys c X)) /\
           (!X Y. X SUBSET Y ==> P X SUBSET P Y) /\
           lh_generated sys DIFF lh_copy_mask c = lh_lfp H /\
           lh_generated sys INTER lh_copy_mask c = P (lh_lfp H) /\
           lh_generated sys = lh_mix c (lh_lfp H) (P (lh_lfp H))`;
  lh_check "LH_RESTORED_INDUCTION" LH_RESTORED_INDUCTION
    `!sys:(num,A,A list,A)lh_system c X Y R.
       lh_generated sys = lh_mix c X Y /\
       (!w. lh_enabled sys w /\ lh_needs sys w (lh_mix c X Y) /\
           (!p. p IN lh_positions sys w ==> R (lh_input_at sys w p))
           ==> R (lh_out sys w))
       ==> !q. q IN lh_mix c X Y ==> R q`;
  lh_check "LH_REPLAY_FILLED" LH_REPLAY_FILLED
    `!k:num->A->bool v d cs rows owner result h c X P prefix names s W old.
       oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
       (!w b. lh_applicable old w /\ c b /\ prefix b = lh_sub s (W (FST (lh_out old w))) ==>
         ?u. u IN lh_shape_set k v d cs rows /\
             lh_shape_index k v d owner result u = (b,SND (lh_out old w)) /\
             lh_filled k v d rows u (lh_mix c X P) /\
             (!p. p IN lh_shape_ports k v d rows u /\ c (FST (lh_shape_target k v d rows u p)) ==>
                lh_child_trace k names s W (lh_prior_inputs old w)
                  (prefix (FST (lh_shape_target k v d rows u p))) (SND (lh_shape_target k v d rows u p))))
       ==> lh_replay_rules k (lh_truth_rules k v d cs rows owner result) c X P prefix names s W old`;
  lh_check "LH_PREDICATE_HEADERS" LH_PREDICATE_HEADERS
    `!k:num->A->bool v d cs rows owner result h c P H.
       let sys = lh_truth_rules k v d cs rows owner result in
       oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
       (!X s. s IN lh_shape_set k v d cs rows /\ c (FST (lh_shape_index k v d owner result s)) /\
              lh_filled k v d rows s (lh_mix c X (P X))
              ==> lh_shape_index k v d owner result s IN P X) /\
       (!X. lh_copy_data k sys c X (P X)) /\
       (!X. H X = lh_pred_f sys c X (P X))
       ==> (!X. P X = lh_lfp (lh_pred_g sys c X)) /\
           (!q. lh_pred_header k v d cs rows owner result q =
             lh_prp k (if c (FST q) then q IN P (lh_lfp H) else q IN lh_lfp H)) /\
           (!R. (!w. lh_enabled sys w /\ lh_needs sys w (lh_mix c (lh_lfp H) (P (lh_lfp H))) /\
                     (!p. p IN lh_positions sys w ==> R (lh_input_at sys w p))
                       ==> R (lh_out sys w))
                ==> !q. q IN lh_mix c (lh_lfp H) (P (lh_lfp H)) ==> R q)`;
  lh_check "LH_TO_PROP_TAIL" LH_TO_PROP_TAIL
    `!xs k:num->A->bool z ys. lh_to_prop k z (APPEND xs ys)
       ==> lh_to_prop k (lh_run_args k z xs) ys`;
  lh_check "LH_TO_PROP_RESULT" LH_TO_PROP_RESULT
    `!k:num->A->bool z xs. lh_to_prop k z xs ==> lh_run_args k z xs IN lh_class k 0`;
  lh_check "LH_CATALOGUE_TYPED" LH_CATALOGUE_TYPED
    `!k:num->A->bool w r d c prefix D.
       (!a. c a ==> ?f us x xs.
          prefix a = lh_call f us (CONS x xs) /\
          !js. js IN D a ==>
            lh_to_prop k (lh_eval k w r d (lh_const_tm f us))
              (APPEND (MAP (lh_eval k w r d) (CONS x xs)) js))
       ==> lh_catalogue k (lh_eval k w r d) c prefix D`;
  lh_check "LH_PUBLIC_TRUTH_CODE" LH_PUBLIC_TRUTH_CODE
    `!k:num->A->bool w r d c prefix D a js.
       lh_catalogue k (lh_eval k w r d) c prefix D /\ c a /\ js IN D a ==>
       lh_prp k ((a,js) IN lh_public_truth k w r d c prefix D) =
          lh_run_args k (lh_eval k w r d (prefix a)) js`;
  lh_check "LH_PUBLIC_COPY_DATA" LH_PUBLIC_COPY_DATA
    `!k:num->A->bool w r d sys c X prefix D rank.
       lh_catalogue k (lh_eval k w r d) c prefix D /\
       lh_prior_blocks sys c D X (lh_public_truth k w r d c prefix D) prefix rank
       ==> lh_copy_data k sys c X (lh_public_truth k w r d c prefix D)`;
  lh_check "LH_PUBLIC_PREDICATE_CODE" LH_PUBLIC_PREDICATE_CODE
    `!k:num->A->bool v d cs rows owner result w r env c prefix D a js.
       lh_catalogue k (lh_eval k w r env) c prefix D /\
       lh_generated (lh_truth_rules k v d cs rows owner result) INTER lh_copy_mask c =
          lh_public_truth k w r env c prefix D /\
       c a /\ js IN D a
       ==> lh_pred_header k v d cs rows owner result (a,js) =
           lh_run_args k (lh_eval k w r env (prefix a)) js`;
  lh_check "LH_LIVE_VAC" LH_LIVE_VAC
    `!k:num->A->bool E c prefix D P L a b f xs.
       oc_sizes k /\ lh_catalogue k E c prefix D /\
       c a /\ c b /\ D a = {[]} /\ D b = {} /\ lh_apps f xs = prefix a
       ==> ALL (\u. TC (lh_mem k) (E u) (E f)) xs /\ lh_member_good D P L b`;
  lh_check "LH_NO_CAPTURE" LH_NO_CAPTURE
    `!f us.
       let t = lh_apply (lh_const_tm f us) (lh_var 0) in
       lh_under 1 (lh_apply (lh_const_tm f us) (lh_var 1)) t /\
       ~lh_under 1 (lh_apply (lh_const_tm f us) (lh_var 0)) t`;
  lh_check "LH_WRAP_SUPPLIED" LH_WRAP_SUPPLIED
    `!names s a:num b:num. lh_from_args names s (lh_apply (s a) (s b))`;
  lh_check "LH_WRAP_PREMISE" LH_WRAP_PREMISE
    `!k:num->A->bool E c prefix D M g s:num->lh_term a b j.
       lh_catalogue k E c prefix D /\ lh_good_args c prefix D M g /\
       (!i. c i /\ D i = {} ==> M i) /\ (!i. g (s i)) /\
       c j /\ prefix j = lh_apply (s a) (s b) ==> M j`;
  lh_check "LH_BOTH_POSITIONS" LH_BOTH_POSITIONS
    `!c prefix s W L i js:A list a b.
       c a /\ c b /\ prefix a = lh_sub s (W i) /\ prefix b = lh_sub s (W i) /\
       lh_matches c prefix s W L (i,js)
       ==> (a,js) IN L /\ (b,js) IN L`;
  lh_check "LH_SIX_SUBSET" LH_SIX_SUBSET
    `!p q:lh_place->bool. p SUBSET q <=>
        (p lh_pos_t ==> q lh_pos_t) /\ (p lh_pos_c ==> q lh_pos_c) /\
        (p lh_pos_d ==> q lh_pos_d) /\ (p lh_pos_a ==> q lh_pos_a) /\
        (p lh_pos_e ==> q lh_pos_e) /\ (p lh_pos_z ==> q lh_pos_z)`;
  lh_check "LH_FIRST_LEAST" LH_FIRST_LEAST
    `!u p. lh_lfp (lh_first_mutual u p) = lh_six F F F p (u /\ p) F`;
  lh_check "LH_SECOND_LEAST" LH_SECOND_LEAST
    `!u t. lh_lfp (lh_second_mutual u t) = lh_six F t t F F F`;
  lh_check "LH_WRAP_LEAST" LH_WRAP_LEAST
    `!f p. lh_lfp (lh_wrap_rule f p) = lh_six F F F F F (f p)`;
  lh_check "LH_FIVE_LEAST" LH_FIVE_LEAST
    `!wrong u t. lh_lfp (lh_five wrong u t) =
       lh_six F t t t (u /\ t) (if wrong then t else u /\ t)`;
  lh_check "LH_WRAP_SHARED" LH_WRAP_SHARED
    `!u t. lh_lfp (lh_five F u t) = lh_separate u t /\
       lh_separate u t = lh_six F t t t (u /\ t) (u /\ t)`;
  lh_check "LH_WRAP_WRONG" LH_WRAP_WRONG
    `lh_lfp (lh_five T F T) lh_pos_z /\ ~lh_separate F T lh_pos_z /\
       ~(lh_lfp (lh_five T F T) = lh_lfp (lh_five F F T))`;
  lh_check "LH_SIX_LEAST" LH_SIX_LEAST
    `!u b. lh_lfp (lh_full_six u b) = lh_six b b b b (u /\ b) (u /\ b)`;
  lh_check "LH_SHARED_PREDICATE" LH_SHARED_PREDICATE
    `!u b. (lh_lfp (lh_full_six u b) lh_pos_t <=> b) /\
       (!i. ~(i = lh_pos_t) ==> (lh_lfp (lh_full_six u b) i <=> lh_separate u b i))`;
  lh_check "LH_NONLEAST_SIX" LH_NONLEAST_SIX
    `!u. let y = lh_six T T T T u u in
       lh_full_six u F y = y /\ ~(lh_lfp (lh_full_six u F) = y)`;;
