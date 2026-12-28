(* Every theorem returned by the stage, including datatype packages. *)
let () =
  let results =
    [LH_PREFIX_SPLIT; LH_AFTER_APPEND; LH_AFTER_MAP; LH_SPECIAL_COMPOSE; LH_FIRSTS_MEM;
     LH_DISCOVERED; LH_KEY_EARLIER; LH_DISCOVERY_INDUCT; LH_UNWRITE; LH_UNWRITE_APPS;
     LH_UNWRITE_VARS; LH_HIT_UNDO; LH_BACK; LH_UNDO_FOUND; LH_REGISTERED_HIT;
     LH_VISIT_INVERSE; LH_UNWALK; LH_UNDO_DISCOVERED; LH_IN_SCAN; LH_CTOR_HITS;
     LH_DECODER_EXISTS; LH_INVERSE_BLOCK;
     LH_SPINE_END; LH_K52_VALUE; LH_SNOC; LH_CTX_LAST; LH_CTX_INIT; LH_N2_HEAD;
     LH_CURRY_TELESCOPE; LH_CURRY_TELESCOPE_STEP; LH_TYPED_ABSTRACT; LH_COPY_TYPE;
     LH_LAM_UNIQUE; LH_PREFIX_EXT; LH_K52_EXT; LH_EXPANSION_GUARDS; LH_PUBLIC_PREFIX;
     LH_SHIFTED; LH_SHIFTED_PUSH; LH_SHIFTED_ARGS; LH_SHIFTED_VARS; LH_HIT_VALUE;
     LH_HIT_VALUE_AT; LH_VISIT_EVAL; LH_WALK_EVAL; LH_PARALLEL; LH_PARALLEL_CONS;
     LH_PARALLEL_WALK; LH_PARALLEL_CURRY; LH_WALK_FIELD_DOMAINS; LH_SPECIAL_DOMAINS;
     LH_PARALLEL_TRANS; LH_EXPANDED_DOMAINS; LH_REPLACE_SPECIAL; LH_DISCOVERED_VALUES;
     LH_ORIGINAL_STEP; LH_COPY_STEP; LH_SPLIT_JOINT; LH_SPLIT_GENERATED; LH_FROZEN_COPIES;
     LH_FALLS; LH_SMALLER_STEP; LH_UNIQUE_DATA;
     LH_LAM_DESCENT; LH_CURRY_DESCENT; LH_ASSEMBLE_DESCENT; LH_NODE_PATH; LH_DIRECT_DESCENT;
     LH_TARGETS; LH_DIRECT_FALLS; LH_CARRIER_VALUES;
     LH_TRACK; LH_TRACK_SHOWS; LH_TRACK_DATA; LH_SEEN; LH_FIRST_LEGAL; LH_SEEN_FIRST;
     LH_OBSERVE_STEP; LH_OBSERVATIONS; LH_DEPTH_RESTORE; LH_SEQUENCE_RESTORE;
     LH_DECODED; LH_ROW_FIELDS; LH_FROM_ROWS; LH_ROW_WIRING; LH_PUBLIC_STEP;
     LH_GENERATED_FALLS; LH_DECODED_FIBERS; LH_PRIOR_ROWS; LH_COPY_EQUATION; LH_RESTORE_DATA;
     LH_DIRECT_TRACK; LH_GEN_DECODED; LH_OLD_ROWS; LH_PRIOR_FIELDS; LH_CURRIED_NODE;
     LH_RESTORE_CONSTRUCTOR; LH_COPIED_ROW; LH_WRITTEN_CHOICES; LH_PRIOR_PRESENTATION;
     LH_ALIAS_ARGUMENT; LH_TWO_KEYS; LH_SHARED_RULES; LH_SHARED_METHOD; LH_SHARED_GENERATED;
     LH_SHARED_APPLICABLE; LH_SHARED_COMPUTE; LH_SHARED_ANSWERS; LH_NESTED_BLOCKED;
     LH_SHARED_VISIT; LH_SHARED_ROUTE] in
  if List.length results <> 111 || List.length (List.sort_uniq compare results) <> 111
  then failwith "Stage 10 inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 10 result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PREFIX_SPLIT" LH_PREFIX_SPLIT
    `!xs:A list n. n <= LENGTH xs ==> APPEND (lh_first_n n xs) (lh_after n xs) = xs`;
  lh_check "LH_AFTER_APPEND" LH_AFTER_APPEND
    `!xs ys:A list. lh_after (LENGTH xs) (APPEND xs ys) = ys`;
  lh_check "LH_AFTER_MAP" LH_AFTER_MAP
    `!xs:A list f:A->B n. MAP f (lh_after n xs) = lh_after n (MAP f xs)`;
  lh_check "LH_SPECIAL_COMPOSE" LH_SPECIAL_COMPOSE
    `(!t s q u v.
         lh_sub v (lh_inst q (lh_sub u (lh_inst s t))) =
         lh_sub (lh_sub v o (lh_inst q o u)) (lh_inst (lh_lsub q o s) t)) /\
      (!es s q u v.
         lh_tsub v (lh_tinst q (lh_tsub u (lh_tinst s es))) =
         lh_tsub (lh_sub v o (lh_inst q o u)) (lh_tinst (lh_lsub q o s) es))`;
  lh_check "LH_FIRSTS_MEM" LH_FIRSTS_MEM
    `!ks:A list x. MEM x (lh_firsts ks) <=> MEM x ks`;
  lh_check "LH_DISCOVERED" LH_DISCOVERED
    `!e s p q fs ps keys hits t.
       lh_discovery e s p q fs ps keys hits /\ MEM t hits ==>
       lh_good_hit ps t /\ MEM (lh_hit_key t) keys`;
  lh_check "LH_KEY_EARLIER" LH_KEY_EARLIER
    `!keys:A list i x. i <= LENGTH keys /\ MEM x (lh_first_n i keys) ==>
         ?j. j < i /\ x = EL j keys`;
  lh_check "LH_DISCOVERY_INDUCT" LH_DISCOVERY_INDUCT
    `!e s p q fs ps keys hits P.
       lh_discovery e s p q fs ps keys hits /\
       (!ks key. ALL P ks /\
         MEM key (MAP lh_hit_key (lh_scan e s p q (APPEND fs (lh_concat_map (lh_bundle ps) ks))))
         ==> P key)
       ==> ALL P keys`;
  lh_check "LH_UNWRITE_APPS" LH_UNWRITE_APPS
    `!xs r d ys f. lh_unwrite r d ys (lh_apps f xs) =
       lh_unwrite r d (APPEND (MAP (lh_unwrite r d []) xs) ys) f`;
  lh_check "LH_UNWRITE_VARS" LH_UNWRITE_VARS
    `!r d n. MAP (lh_unwrite r d []) (lh_vars n d) = lh_vars n d`;
  lh_check "LH_UNDO_FOUND" LH_UNDO_FOUND
    `!q r p fs us qs f d xs.
       lh_hit_undo q r p (lh_found (lh_nested fs us qs) f d xs) <=>
       (!tail. r d (q (lh_nested fs us qs) f) (FST p) (APPEND (lh_vars (SND p) d) tail) =
               lh_call f us (APPEND xs tail))`;
  lh_check "LH_REGISTERED_HIT" LH_REGISTERED_HIT
    `!q names old p ps t.
       SND p = LENGTH (ps:lh_entry list) /\ lh_good_hit ps t /\
       (!fs us qs f d xs. t = lh_found (lh_nested fs us qs) f d xs ==>
          MEM (q (lh_nested fs us qs) f) names /\
          old (q (lh_nested fs us qs) f) = (f,us,qs))
       ==> lh_hit_undo q (lh_back names old (SND p)) p t`;
  lh_check "LH_VISIT_INVERSE" LH_VISIT_INVERSE
    `!e s p q d f us xs ys r.
       ALL (lh_hit_undo q r p) (FST (lh_visit e s p q d f us xs ys)) /\
       (!zs. r d f us zs = lh_call f us zs) /\
       MAP (lh_unwrite r d []) ys = xs ==>
       lh_unwrite r d [] (SND (lh_visit e s p q d f us xs ys)) = lh_call f us xs`;
  lh_check "LH_UNWALK" LH_UNWALK
    `!t e s p q names old d xs ys.
       let r = lh_back names old (SND p) in
       lh_absent names t /\
       ALL (lh_hit_undo q r p) (FST (lh_walk e s p q d xs ys t)) /\
       MAP (lh_unwrite r d []) ys = xs
       ==> lh_unwrite r d [] (SND (lh_walk e s p q d xs ys t)) = lh_apps t xs`;
  lh_check "LH_UNDO_DISCOVERED" LH_UNDO_DISCOVERED
    `!e s p q fs ps keys hits names old t.
       lh_discovery e s p q fs ps keys hits /\ SND p = LENGTH ps /\
       (!gs us qs f d xs. MEM (lh_nested gs us qs) keys /\
          MEM (lh_found (lh_nested gs us qs) f d xs) hits ==>
          MEM (q (lh_nested gs us qs) f) names /\
          old (q (lh_nested gs us qs) f) = (f,us,qs)) /\
       lh_absent names t /\
       (!u. MEM u (FST (lh_walk e s p q 0 [] [] t)) ==> MEM u hits)
       ==> lh_unwrite (lh_back names old (SND p)) 0 [] (SND (lh_walk e s p q 0 [] [] t)) = t`;
  lh_check "LH_IN_SCAN" LH_IN_SCAN
    `!xs:A list f:A->B list x y. MEM x xs /\ MEM y (f x) ==> MEM y (lh_concat_map f xs)`;
  lh_check "LH_CTOR_HITS" LH_CTOR_HITS
    `!e s p q fs ps keys hits a c u.
       lh_discovery e s p q fs ps keys hits /\
       MEM a (APPEND fs (lh_concat_map (lh_bundle ps) keys)) /\ MEM c (lh_ctors a) /\
       MEM u (FST (lh_walk e s p q 0 [] [] (lh_close (lh_fields c) (lh_sort_tm lh_zero))))
       ==> MEM u hits`;
  lh_check "LH_DECODER_EXISTS" LH_DECODER_EXISTS
    `!q:lh_instance->num->num hits.
       (!a f n xs b g m ys.
          MEM (lh_found a f n xs) hits /\ MEM (lh_found b g m ys) hits /\
          q a f = q b g ==> a = b /\ f = g)
       ==> ?old. !fs us qs f n xs. MEM (lh_found (lh_nested fs us qs) f n xs) hits
           ==> old (q (lh_nested fs us qs) f) = (f,us,qs)`;
  lh_check "LH_INVERSE_BLOCK" LH_INVERSE_BLOCK
    `!e s p q fs ps keys hits names.
       lh_discovery e s p q fs ps keys hits /\ SND p = LENGTH ps /\
       (!a f n xs. MEM (lh_found a f n xs) hits ==> MEM (q a f) names) /\
       (!a f n xs b g m ys.
          MEM (lh_found a f n xs) hits /\ MEM (lh_found b g m ys) hits /\
          q a f = q b g ==> a = b /\ f = g)
       ==> ?old. !a c.
         MEM a (APPEND fs (lh_concat_map (lh_bundle ps) keys)) /\ MEM c (lh_ctors a) /\
         lh_absent names (lh_close (lh_fields c) (lh_sort_tm lh_zero))
         ==> lh_unwrite (lh_back names old (SND p)) 0 []
                (SND (lh_walk e s p q 0 [] [] (lh_close (lh_fields c) (lh_sort_tm lh_zero)))) =
             lh_close (lh_fields c) (lh_sort_tm lh_zero)`;
  lh_check "LH_SPINE_END" LH_SPINE_END
    `!xs r cap p g f a t.
       lh_spine r cap p g f a xs t ==> lh_has p g (lh_apps f xs) t`;
  lh_check "LH_K52_VALUE" LH_K52_VALUE
    `!k:num->A->bool w e m r cap ps us qs f d.
       oc_sizes k /\ lh_realization k w e m r cap /\ lh_k52 e m r cap ps us qs f /\
       lh_fits k w r ps d ==>
       lh_eval k w r d (lh_call (lh_name f) us qs) IN
         lh_el k (lh_eval k w r d (lh_close (lh_indices (lh_special ps us qs f))
                   (lh_sort_tm (lh_height (lh_special ps us qs f)))))`;
  lh_check "LH_SNOC" LH_SNOC
    `!g h:A list x y. APPEND g [x] = APPEND h [y] <=> g = h /\ x = y`;
  lh_check "LH_CTX_LAST" LH_CTX_LAST
    `!e m r cap g y. lh_derives e m r cap (lh_ctx (APPEND g [y]))
       ==> lh_derives e m r cap (lh_ctx g) /\
           (!a. y = lh_assume a ==> ?u. lh_derives e m r cap (lh_eq g a a (lh_sort_tm u)))`;
  lh_check "LH_CTX_INIT" LH_CTX_INIT
    `!xs e m r cap g. lh_derives e m r cap (lh_ctx (APPEND g xs))
       ==> lh_derives e m r cap (lh_ctx g)`;
  lh_check "LH_N2_HEAD" LH_N2_HEAD
    `!k:num->A->bool w e m r cap g a xs.
       oc_sizes k /\ lh_realization k w e m r cap /\ lh_n2 e m r cap g (CONS (lh_assume a) xs)
       ==> lh_n2 e m r cap (lh_ext g a) xs /\
           ?i. !d. lh_fits k w r g d ==> lh_eval k w r d a IN lh_class k i`;
  lh_check "LH_CURRY_TELESCOPE_STEP" LH_CURRY_TELESCOPE_STEP
    `!k:num->A->bool w r d a zs f.
       lh_curry_telescope k w r d (CONS (lh_assume a) zs) f =
       lh_lam k (lh_eval k w r d a) (\x. lh_curry_telescope k w r (lh_push x d) zs f)`;
  lh_check "LH_TYPED_ABSTRACT" LH_TYPED_ABSTRACT
    `!es k:num->A->bool w e m r cap g f z j.
       oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
       lh_n2 e m r cap g es /\
       (!d. lh_fits k w r (APPEND g es) d ==>
            lh_eval k w r d z IN lh_class k j /\ f d IN lh_el k (lh_eval k w r d z))
       ==> ?i. !d. lh_fits k w r g d ==>
         lh_eval k w r d (lh_close es z) IN lh_class k i /\
         lh_curry_telescope k w r d es f IN lh_el k (lh_eval k w r d (lh_close es z))`;
  lh_check "LH_COPY_TYPE" LH_COPY_TYPE
    `!k:num->A->bool w e m r cap ps a h f.
       oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders (lh_indices a) /\
       lh_n2 e m r cap ps (lh_indices a) /\ lh_q1 r h a /\
       (!d. lh_fits k w r (APPEND ps (lh_indices a)) d ==> f d IN lh_class k (lh_leval r h))
       ==> !d. lh_fits k w r ps d ==>
         lh_curry_telescope k w r d (lh_indices a) f IN
         lh_el k (lh_eval k w r d (lh_close (lh_indices a) (lh_sort_tm (lh_height a))))`;
  lh_check "LH_LAM_UNIQUE" LH_LAM_UNIQUE
    `!k:num->A->bool i j a b f z.
       oc_sizes k /\ lh_typed k i j a b /\ lh_section k a b f /\
       z IN lh_el k (lh_pi k a b) /\
       (!x. x IN lh_el k a /\ lh_app k z x IN lh_el k (b x) ==> lh_app k z x = f x)
       ==> z = lh_lam k a f`;
  lh_check "LH_PREFIX_EXT" LH_PREFIX_EXT
    `!es k:num->A->bool w e m r cap g f z j.
       oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
       lh_n2 e m r cap g es /\
       (!d. lh_fits k w r (APPEND g es) d ==>
            lh_eval k w r d z IN lh_class k j /\ f d IN lh_el k (lh_eval k w r d z))
       ==> !d y. lh_fits k w r g d /\ y IN lh_el k (lh_eval k w r d (lh_close es z)) /\
                 (!xs u. lh_walk_fields k w r d es xs u ==> lh_run_args k y xs = f u)
                 ==> y = lh_curry_telescope k w r d es f`;
  lh_check "LH_K52_EXT" LH_K52_EXT
    `!k:num->A->bool w e sigs m r cap ps us qs f d h a c.
       oc_sizes k /\ lh_realization k w e m r cap /\ lh_realization k w sigs m r cap /\
       lh_k52 sigs m r cap ps us qs f /\
       lh_fits k w r ps d /\ a = lh_special ps us qs f /\ lh_binders (lh_indices a) /\
       lh_n2 e m r cap ps (lh_indices a) /\ lh_q1 r h a /\
       (!u. lh_fits k w r (APPEND ps (lh_indices a)) u ==> c u IN lh_class k (lh_leval r h)) /\
       (!xs u. lh_walk_fields k w r d (lh_indices a) xs u ==>
         lh_run_args k (lh_eval k w r d (lh_call (lh_name f) us qs)) xs = c u)
       ==> lh_eval k w r d (lh_call (lh_name f) us qs) =
           lh_curry_telescope k w r d (lh_indices a) c`;
  lh_check "LH_EXPANSION_GUARDS" LH_EXPANSION_GUARDS
    `!e m r cap fs ps h keys hits wide vs gs us qs f.
       lh_expansion e m r cap fs ps h keys hits wide vs /\
       MEM (lh_nested gs us qs) keys /\ MEM f gs ==>
       lh_k52 (APPEND e (lh_permit r (lh_headers m fs))) m r cap ps us qs f /\
       lh_n2 e m r cap ps (lh_indices (lh_special ps us qs f)) /\
       lh_q1 r h (lh_special ps us qs f)`;
  lh_check "LH_PUBLIC_PREFIX" LH_PUBLIC_PREFIX
    `!k:num->A->bool w e m r cap fs ps h keys hits wide vs gs us qs f d c.
       let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
       let a = lh_special ps us qs f in
       oc_sizes k /\ lh_realization k w e m r cap /\ lh_realization k w sigs m r cap /\
       lh_expansion e m r cap fs ps h keys hits wide vs /\
       MEM (lh_nested gs us qs) keys /\ MEM f gs /\
       lh_fits k w r ps d /\ lh_binders (lh_indices a) /\
       (!u. lh_fits k w r (APPEND ps (lh_indices a)) u ==> c u IN lh_class k (lh_leval r h)) /\
       (!xs u. lh_walk_fields k w r d (lh_indices a) xs u ==>
         lh_run_args k (lh_eval k w r d (lh_call (lh_name f) us qs)) xs = c u)
       ==> lh_eval k w r d (lh_call (lh_name f) us qs) =
           lh_curry_telescope k w r d (lh_indices a) c`;
  lh_check "LH_SHIFTED_PUSH" LH_SHIFTED_PUSH
    `!d:num->A n u x. lh_shifted d n u ==> lh_shifted d (SUC n) (lh_push x u)`;
  lh_check "LH_SHIFTED_ARGS" LH_SHIFTED_ARGS
    `!k:num->A->bool w r d n u xs.
       lh_shifted d n u ==> MAP (lh_eval k w r u) (MAP (lh_weaken n) xs) =
                             MAP (lh_eval k w r d) xs`;
  lh_check "LH_SHIFTED_VARS" LH_SHIFTED_VARS
    `!k:num->A->bool w r d n u l.
       lh_shifted d n u ==> MAP (lh_eval k w r u) (lh_vars l n) =
                             MAP (lh_eval k w r d) (lh_vars l 0)`;
  lh_check "LH_HIT_VALUE_AT" LH_HIT_VALUE_AT
    `!k:num->A->bool w r d p q ps t.
       lh_good_hit ps t /\
       (!fs us qs f n xs. t = lh_found (lh_nested fs us qs) f n xs ==>
         lh_eval k w r d (lh_call (q (lh_nested fs us qs) f) (FST p) (lh_vars (SND p) 0)) =
         lh_eval k w r d (lh_call f us qs))
       ==> lh_hit_value k w r d p q t`;
  lh_check "LH_VISIT_EVAL" LH_VISIT_EVAL
    `!k:num->A->bool w r d e s p q n u f us xs ys.
       lh_shifted d n u /\ ALL (lh_hit_value k w r d p q) (FST (lh_visit e s p q n f us xs ys)) /\
       MAP (lh_eval k w r u) ys = MAP (lh_eval k w r u) xs
       ==> lh_eval k w r u (SND (lh_visit e s p q n f us xs ys)) =
           lh_eval k w r u (lh_call f us xs)`;
  lh_check "LH_WALK_EVAL" LH_WALK_EVAL
    `!d:num->A. !t k:num->A->bool w r e s p q n u xs ys.
       lh_shifted d n u /\ ALL (lh_hit_value k w r d p q) (FST (lh_walk e s p q n xs ys t)) /\
       MAP (lh_eval k w r u) ys = MAP (lh_eval k w r u) xs
       ==> lh_eval k w r u (SND (lh_walk e s p q n xs ys t)) =
           lh_eval k w r u (lh_apps t xs)`;
  lh_check "LH_PARALLEL_CONS" LH_PARALLEL_CONS
    `!k:num->A->bool w r d a zs w' r' u b ts f:(num->A)->B g.
       lh_parallel k w r d (CONS (lh_assume a) zs) w' r' u (CONS (lh_assume b) ts) f g <=>
       lh_eval k w r d a = lh_eval k w' r' u b /\
       (!x. x IN lh_el k (lh_eval k w r d a) ==>
         lh_parallel k w r (lh_push x d) zs w' r' (lh_push x u) ts f g)`;
  lh_check "LH_PARALLEL_WALK" LH_PARALLEL_WALK
    `!zs k:num->A->bool w r d w' r' u bs f:(num->A)->B g ys z.
       lh_parallel k w r d zs w' r' u bs f g ==>
       ((?e. lh_walk_fields k w r d zs ys e /\ f e = z) <=>
        (?e. lh_walk_fields k w' r' u bs ys e /\ g e = z))`;
  lh_check "LH_PARALLEL_CURRY" LH_PARALLEL_CURRY
    `!zs k:num->A->bool w r d w' r' u bs f g.
       lh_parallel k w r d zs w' r' u bs f g ==>
       lh_curry_telescope k w r d zs f = lh_curry_telescope k w' r' u bs g`;
  lh_check "LH_WALK_FIELD_DOMAINS" LH_WALK_FIELD_DOMAINS
    `!zs k:num->A->bool w r d e s p q n u bs f:(num->A)->B.
       lh_binders zs /\ lh_binders bs /\ LENGTH bs = LENGTH zs /\ lh_shifted d n u /\
       ALL (lh_hit_value k w r d p q)
           (FST (lh_walk e s p q n [] [] (lh_close zs (lh_sort_tm lh_zero)))) /\
       lh_close bs (lh_sort_tm lh_zero) =
          SND (lh_walk e s p q n [] [] (lh_close zs (lh_sort_tm lh_zero)))
       ==> lh_parallel k w r u zs w r u bs f f`;
  lh_check "LH_SPECIAL_DOMAINS" LH_SPECIAL_DOMAINS
    `!zs k:num->A->bool w r d s l js.
       lh_binders zs ==>
       lh_parallel k w (lh_leval r o l) (lh_eval k w r d o s) zs
         w r d (lh_tsub s (lh_tinst l zs))
         (\u. MAP (lh_eval k w (lh_leval r o l) u) js)
         (\u. MAP (lh_eval k w r u)
           (MAP (lh_sub (ITER (LENGTH zs) lh_lift s) o lh_inst l) js))`;
  lh_check "LH_PARALLEL_TRANS" LH_PARALLEL_TRANS
    `!zs k:num->A->bool w r d w' r' u bs w'' r'' v ts f:(num->A)->B g h.
       lh_parallel k w r d zs w' r' u bs f g /\
       lh_parallel k w' r' u bs w'' r'' v ts g h
       ==> lh_parallel k w r d zs w'' r'' v ts f h`;
  lh_check "LH_EXPANDED_DOMAINS" LH_EXPANDED_DOMAINS
    `!zs k:num->A->bool w r d e s p q rename j ps js b.
       lh_binders zs /\ lh_binders (lh_fields b) /\
       lh_expand_ctor e s p q rename (lh_con j ps zs js) b /\
       ALL (lh_hit_value k w r d p q)
           (FST (lh_walk e s p q 0 [] [] (lh_close zs (lh_sort_tm lh_zero))))
       ==> lh_parallel k w r d zs w r d (lh_fields b)
             (\u. MAP (lh_eval k w r u) js)
             (\u. MAP (lh_eval k w r u) (lh_results b))`;
  lh_check "LH_REPLACE_SPECIAL" LH_REPLACE_SPECIAL
    `!k:num->A->bool w r d e s p q rename ps us qs a b.
       lh_binders (lh_fields a) /\ lh_binders (lh_fields (lh_special_ctor ps us qs a)) /\
       lh_binders (lh_fields b) /\
       lh_expand_ctor e s p q rename (lh_special_ctor ps us qs a) b /\
       ALL (lh_hit_value k w r d p q)
           (FST (lh_walk e s p q 0 [] []
             (lh_close (lh_fields (lh_special_ctor ps us qs a)) (lh_sort_tm lh_zero))))
       ==> lh_parallel k w (lh_leval r o lh_actuals us)
              (lh_eval k w r d o lh_feed lh_var qs) (lh_fields a) w r d (lh_fields b)
             (\u. MAP (lh_eval k w (lh_leval r o lh_actuals us) u) (lh_results a))
             (\u. MAP (lh_eval k w r u) (lh_results b))`;
  lh_check "LH_DISCOVERED_VALUES" LH_DISCOVERED_VALUES
    `!k:num->A->bool w r d e s p q fs ps keys hits a c.
       lh_discovery e s p q fs ps keys hits /\
       MEM a (APPEND fs (lh_concat_map (lh_bundle ps) keys)) /\ MEM c (lh_ctors a) /\
       (!gs us qs f n xs. MEM (lh_nested gs us qs) keys /\
          MEM (lh_found (lh_nested gs us qs) f n xs) hits ==>
          lh_eval k w r d (lh_call (q (lh_nested gs us qs) f) (FST p) (lh_vars (SND p) 0)) =
          lh_eval k w r d (lh_call f us qs))
       ==> ALL (lh_hit_value k w r d p q)
             (FST (lh_walk e s p q 0 [] [] (lh_close (lh_fields c) (lh_sort_tm lh_zero))))`;
  lh_check "LH_SPLIT_JOINT" LH_SPLIT_JOINT
    `!s:(I,P,V,W)lh_system c.
       lh_joint (lh_original_step s c) (lh_copy_step s c)`;
  lh_check "LH_SPLIT_GENERATED" LH_SPLIT_GENERATED
    `!s:(I,P,V,W)lh_system c.
       lh_least_pair (lh_original_step s c) (lh_copy_step s c)
         (lh_generated s DIFF c) (lh_generated s INTER c)`;
  lh_check "LH_FROZEN_COPIES" LH_FROZEN_COPIES
    `!s:(I,P,V,W)lh_system c. lh_generated s INTER c =
        lh_lfp (lh_copy_step s c (lh_generated s DIFF c))`;
  lh_check "LH_SMALLER_STEP" LH_SMALLER_STEP
    `!k s:(I,P,A,W)lh_system D X Y q.
       lh_falls k s D X /\ D (FST q) /\
       (!p. D (FST p) /\ TC (lh_mem k) (SND p) (SND q) /\ p IN X ==> p IN Y) /\
       lh_gen_step s X q ==> lh_gen_step s Y q`;
  lh_check "LH_UNIQUE_DATA" LH_UNIQUE_DATA
    `!k s:(I,P,A,W)lh_system D C X.
       oc_sizes k /\ lh_falls k s D X /\ lh_falls k s D (lh_generated s) /\
       (!q. D (FST q) ==>
            (q IN X <=> if C (FST q) then lh_gen_step s X q else q IN lh_generated s))
       ==> !z q. SND q = z /\ D (FST q) ==> (q IN X <=> q IN lh_generated s)`;
  lh_check "LH_LAM_DESCENT" LH_LAM_DESCENT
    `!k:num->A->bool i a f x.
       oc_sizes k /\ 0 < i /\ lh_visible k i a /\
       (!y. y IN lh_el k a ==> f y IN lh_stage k i) /\
       x IN lh_el k a /\ ~(f x = lh_star k)
       ==> ~(lh_lam k a f = lh_star k) /\ TC (lh_mem k) (f x) (lh_lam k a f)`;
  lh_check "LH_CURRY_DESCENT" LH_CURRY_DESCENT
    `!es k:num->A->bool v i d f u.
       oc_sizes k /\ 0 < i /\ lh_bounded k v i d es /\
       (!t. t IN lh_samples k v d es ==> f t IN lh_stage k i) /\
       u IN lh_samples k v d es /\ ~(f u = lh_star k)
       ==> ~(lh_curry_inputs k v d es f = lh_star k) /\
           (f u = lh_curry_inputs k v d es f \/
            TC (lh_mem k) (f u) (lh_curry_inputs k v d es f))`;
  lh_check "LH_ASSEMBLE_DESCENT" LH_ASSEMBLE_DESCENT
    `!zs k:num->A->bool v i d j x f u.
       oc_sizes k /\ 0 < i /\ lh_layout k v i d zs /\ x IN lh_choices k v d zs /\
       (!y. y IN lh_ports k v d zs j x ==> f y IN lh_stage k i) /\
       u IN lh_ports k v d zs j x /\ ~(f u = lh_star k)
       ==> ?z. MEM z (lh_assemble k v d zs j x f F) /\
               (f u = z \/ TC (lh_mem k) (f u) z)`;
  lh_check "LH_NODE_PATH" LH_NODE_PATH
    `!k:num->A->bool l ys x.
       oc_sizes k /\ lh_valid k l /\ ALL (lh_valid k) ys /\
       (?z. MEM z ys /\ (x = z \/ TC (lh_mem k) x z))
       ==> TC (lh_mem k) x (lh_node k l ys)`;
  lh_check "LH_DIRECT_DESCENT" LH_DIRECT_DESCENT
    `!k:num->A->bool h v d b tab cs rows owner result tag s f u.
       lh_direct_ready k h v d b tab cs rows /\ s IN lh_shape_set k v d cs rows /\
       (!x. x IN lh_shape_ports k v d rows s ==> f x IN lh_stage k h) /\
       u IN lh_shape_ports k v d rows s /\ ~(f u = lh_star k)
       ==> TC (lh_mem k) (f u) (lh_direct_node k h v d b tab rows owner result tag s f)`;
  lh_check "LH_DIRECT_FALLS" LH_DIRECT_FALLS
    `!k:num->A->bool h v d b tab cs rows owner result tag D X.
       lh_direct_ready k h v d b tab cs rows /\ lh_targets k v d cs rows owner result D /\
       (!q z. D q /\ (q,z) IN X ==> z IN lh_stage k h /\ ~(z = lh_star k))
       ==> lh_falls k (lh_direct_rules k h v d b tab cs rows owner result tag) D X`;
  lh_check "LH_CARRIER_VALUES" LH_CARRIER_VALUES
    `!k:num->A->bool h r p s z.
       oc_sizes k /\ lh_ind_carrier k r p s /\ s IN lh_stage k h /\ z IN lh_elts k s
       ==> z IN lh_stage k h /\ ~(z = lh_star k)`;
  lh_check "LH_TRACK_SHOWS" LH_TRACK_SHOWS
    `!k:num->A->bool h r a t z n u.
       oc_sizes k /\ 0 < h /\ lh_track k h r a t z /\ (!m. m <= n ==> u m = t m)
       ==> lh_shows k h r n u z`;
  lh_check "LH_TRACK_DATA" LH_TRACK_DATA
    `!k:num->A->bool h r a t z.
       oc_sizes k /\ lh_track k h r a t z ==>
       z IN lh_class k h /\
       z = lh_ty k h (lh_tag k 9 [r;lh_series k t]) a (lh_code k (lh_el k z)) /\
       (!x. x IN lh_el k z ==> x IN lh_stage k h /\ ~(x = lh_star k))`;
  lh_check "LH_SEEN_FIRST" LH_SEEN_FIRST
    `!zs k:num->A->bool h v d b c D n t.
       oc_sizes k /\ 0 < h /\ lh_layout k v h d zs /\ lh_first_legal k v d D zs /\
       (!q. D q ==> lh_shows k h (b (FST q)) n (\m. t m q) (c q))
       ==> lh_first_view k v d b n t zs = lh_seen k v d c n zs`;
  lh_check "LH_OBSERVE_STEP" LH_OBSERVE_STEP
    `!k:num->A->bool h v d b tab c D n q.
       oc_sizes k /\ 0 < h /\ lh_presents k h v d b tab /\
       ALL (lh_first_legal k v d D) (tab (FST q)) /\
       (!i. D i ==> lh_shows k h (b (FST i)) n
                       (\m. lh_level_view k h v d b tab m i) (c i))
       ==> lh_level_view k h v d b tab (SUC n) q =
           lh_tuple k [lh_seed k h b q; lh_tuple k (MAP (lh_seen k v d c n) (tab (FST q)))]`;
  lh_check "LH_DEPTH_RESTORE" LH_DEPTH_RESTORE
    `!k:num->A->bool h v d b tab D c t desc.
       oc_sizes k /\ 0 < h /\ lh_presents k h v d b tab /\
       (!q. D q ==> lh_track k h (b (FST q)) (desc q) (\n. t n q) (c q)) /\
       lh_observations k h v d b tab D c t
       ==> !n q. D q ==> lh_level_view k h v d b tab n q = t n q`;
  lh_check "LH_SEQUENCE_RESTORE" LH_SEQUENCE_RESTORE
    `!k:num->A->bool h v d b tab D c t desc.
       oc_sizes k /\ 0 < h /\ lh_presents k h v d b tab /\
       (!q. D q ==> lh_track k h (b (FST q)) (desc q) (\n. t n q) (c q)) /\
       lh_observations k h v d b tab D c t
       ==> !q. D q ==> lh_sequence k h v d b tab q = lh_series k (\n. t n q)`;
  lh_check "LH_ROW_WIRING" LH_ROW_WIRING
    `!k:num->A->bool h v d b tab cs rows owner result D c s.
       lh_direct_ready k h v d b tab cs rows /\ lh_targets k v d cs rows owner result D /\
       (!q. D q ==> c q IN lh_class k h) /\
       s IN lh_shape_set k v d cs rows /\ D (lh_shape_index k v d owner result s)
       ==> lh_wired k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s))
                    (c o lh_shape_target k v d rows s)`;
  lh_check "LH_PUBLIC_STEP" LH_PUBLIC_STEP
    `!k:num->A->bool h v d b tab cs rows owner result tag D c q z.
       lh_direct_ready k h v d b tab cs rows /\ lh_targets k v d cs rows owner result D /\
       (!i. D i ==> c i IN lh_class k h) /\ D q
       ==> (lh_gen_step (lh_direct_rules k h v d b tab cs rows owner result tag)
                        (lh_decoded k c) (q,z) <=>
            lh_from_rows k v d b cs rows owner result tag (lh_sequence k h v d b tab)
                         (lh_row_fields k v d rows c) q z)`;
  lh_check "LH_GENERATED_FALLS" LH_GENERATED_FALLS
    `!k:num->A->bool h v d b tab cs rows owner result tag D.
       lh_direct_ready k h v d b tab cs rows /\ lh_targets k v d cs rows owner result D
       ==> lh_falls k (lh_direct_rules k h v d b tab cs rows owner result tag) D
                (lh_generated (lh_direct_rules k h v d b tab cs rows owner result tag))`;
  lh_check "LH_DECODED_FIBERS" LH_DECODED_FIBERS
    `!k:num->A->bool s:(I,A,A,W)lh_system D C c.
       oc_sizes k /\ lh_falls k s D (lh_decoded k c) /\ lh_falls k s D (lh_generated s) /\
       (!q z. D q ==> (z IN lh_el k (c q) <=>
         if C q then lh_gen_step s (lh_decoded k c) (q,z) else z IN lh_fiber s q))
       ==> !q. D q ==> lh_el k (c q) = lh_fiber s q`;
  lh_check "LH_COPY_EQUATION" LH_COPY_EQUATION
    `!k:num->A->bool h v d b tab cs rows owner result tag D C c t fields.
       lh_direct_ready k h v d b tab cs rows /\ lh_targets k v d cs rows owner result D /\
       (!i. D i ==> c i IN lh_class k h) /\
       (!q. D q ==> lh_sequence k h v d b tab q = lh_series k (\n. t n q)) /\
       lh_prior_rows k v d b cs rows owner result tag D C c t fields
       ==> !q z. D q /\ C q ==> (z IN lh_el k (c q) <=>
            lh_gen_step (lh_direct_rules k h v d b tab cs rows owner result tag)
                        (lh_decoded k c) (q,z))`;
  lh_check "LH_RESTORE_DATA" LH_RESTORE_DATA
    `!k:num->A->bool h v d b tab cs rows owner result tag D C c t desc fields.
       lh_direct_ready k h v d b tab cs rows /\ lh_targets k v d cs rows owner result D /\
       (!q. D q ==> lh_track k h (b (FST q)) (desc q) (\n. t n q) (c q)) /\
       lh_observations k h v d b tab D c t /\
       lh_prior_rows k v d b cs rows owner result tag D C c t fields /\
       (!q. D q /\ ~C q ==> lh_el k (c q) =
          lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q)
       ==> !q. D q ==>
          lh_sequence k h v d b tab q = lh_series k (\n. t n q) /\
          lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q = lh_el k (c q) /\
          lh_direct_header k h v d b tab cs rows owner result tag desc q = c q`;
  lh_check "LH_DIRECT_TRACK" LH_DIRECT_TRACK
    `!k:num->A->bool h v d b tab cs rows owner result tag desc q.
       lh_direct_ready k h v d b tab cs rows /\ desc q IN lh_stage k h
       ==> lh_track k h (b (FST q)) (desc q) (\n. lh_level_view k h v d b tab n q)
             (lh_direct_header k h v d b tab cs rows owner result tag desc q)`;
  lh_check "LH_GEN_DECODED" LH_GEN_DECODED
    `!k:num->A->bool s:(I,A,A,W)lh_system c.
       (!i. lh_el k (c i) = lh_fiber s i) ==>
       !i z. lh_gen_step s (lh_decoded k c) (i,z) <=> z IN lh_el k (c i)`;
  lh_check "LH_OLD_ROWS" LH_OLD_ROWS
    `!k:num->A->bool h v d b tab cs rows owner result tag desc c.
       lh_direct_ready k h v d b tab cs rows /\ (!q. desc q IN lh_stage k h) /\
       c = lh_direct_header k h v d b tab cs rows owner result tag desc
       ==> !q z. z IN lh_el k (c q) <=>
           lh_from_rows k v d b cs rows owner result tag (lh_sequence k h v d b tab)
              (lh_row_fields k v d rows c) q z`;
  lh_check "LH_PRIOR_FIELDS" LH_PRIOR_FIELDS
    `!zs k:num->A->bool w r d bs w' r' u f:(num->A)->B g ys.
       lh_parallel k w r d zs w' r' u bs f g ==>
         ((?e. lh_walk_fields k w r d zs ys e) <=> (?e. lh_walk_fields k w' r' u bs ys e))`;
  lh_check "LH_RESTORE_CONSTRUCTOR" LH_RESTORE_CONSTRUCTOR
    `!zs k:num->A->bool w r d bs w' r' u f:(num->A)->B g l l' xs.
       lh_parallel k w r d zs w' r' u bs f g /\
       (!ys e. lh_walk_fields k w r d zs ys e ==> l (f e) = l' (f e))
       ==> lh_curried_node k w r d zs xs f l = lh_curried_node k w' r' u bs xs g l'`;
  lh_check "LH_COPIED_ROW" LH_COPIED_ROW
    `!zs k:num->A->bool w exp m r cap q fs ps h g c u i js ss slots ts d j x b ys
        w' r' d' prior f:(num->A)->B l.
       oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
       lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps h g c u i js zs ss slots ts /\
       lh_wired k (lh_eval k w r) (d o u) slots j x b /\
       lh_aligned k w r m fs ps (LENGTH g) d (d o u) slots j x b /\
       lh_parallel k w' r' d' prior w r d zs f l
       ==> (lh_actual_fields k (lh_eval k w r) (d o u) slots j x b ys <=>
            lh_match_given k slots x ys /\ ?e. lh_walk_fields k w' r' d' prior ys e)`;
  lh_check "LH_WRITTEN_CHOICES" LH_WRITTEN_CHOICES
    `!zs k:num->A->bool w exp m r cap q fs ps h g c u i js ss slots ts d ys e.
       oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
       lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps h g c u i js zs ss slots ts /\
       lh_walk_fields k w r d zs ys e
       ==> lh_field_tuple k slots ys IN lh_choices k (lh_eval k w r) (d o u) slots /\
           lh_valid k (lh_field_tuple k slots ys) /\
           lh_match_given k slots (lh_field_tuple k slots ys) ys`;
  lh_check "LH_PRIOR_PRESENTATION" LH_PRIOR_PRESENTATION
    `!k:num->A->bool h v d b tab cs rows owner result tag D C c t prior.
       lh_direct_ready k h v d b tab cs rows /\
       (!q z. D q /\ C q ==> (z IN lh_el k (c q) <=>
         ?j ys. j IN cs /\ prior q j ys /\
           z = lh_node k (lh_tuple k [b (FST q);lh_series k (\n. t n q);lh_nat k (tag j)]) ys)) /\
       (!q j ys. D q /\ C q /\ j IN cs /\ prior q j ys ==>
         lh_field_tuple k (rows j) ys IN lh_choices k v d (rows j) /\
         lh_match_given k (rows j) (lh_field_tuple k (rows j) ys) ys /\
         q = lh_index_at v (lh_extend_tuple k d (lh_field_tuple k (rows j) ys)) (owner j) (result j)) /\
       (!s ys. s IN lh_shape_set k v d cs rows /\ D (lh_shape_index k v d owner result s) /\
              C (lh_shape_index k v d owner result s) ==>
          (lh_row_fields k v d rows c s ys <=>
           lh_match_given k (rows (lh_row_number k s)) (SND (lh_unpair k s)) ys /\
           prior (lh_shape_index k v d owner result s) (lh_row_number k s) ys))
       ==> ?fields. lh_prior_rows k v d b cs rows owner result tag D C c t fields`;
  lh_check "LH_ALIAS_ARGUMENT" LH_ALIAS_ARGUMENT
    `!k:num->A->bool w r d a x i.
       oc_sizes k /\ lh_eval k w r d a IN lh_class k i /\
       lh_eval k w r d x IN lh_el k (lh_eval k w r d a)
       ==> lh_eval k w r d (lh_apply (lh_lam_tm a (lh_var 0)) x) = lh_eval k w r d x`;
  lh_check "LH_TWO_KEYS" LH_TWO_KEYS
    `!fs us a x.
       let q = lh_nested fs us [x] in
       let r = lh_nested fs us [lh_apply (lh_lam_tm a (lh_var 0)) x] in
       ~(q = r) /\ lh_firsts [q;r;q] = [q;r]`;
  lh_check "LH_SHARED_GENERATED" LH_SHARED_GENERATED
    `!xs:A list i. ~(i = 2) ==> (i,xs) IN lh_generated lh_shared_rules`;
  lh_check "LH_SHARED_APPLICABLE" LH_SHARED_APPLICABLE
    `!xs:A list i. lh_applicable lh_shared_rules (i,xs)`;
  lh_check "LH_SHARED_COMPUTE" LH_SHARED_COMPUTE
    `!i xs:A list.
       lh_answer lh_shared_rules (\w. (:num)) lh_shared_method (i,xs) =
       lh_shared_method (i,xs)
         (\p. lh_answer lh_shared_rules (\w. (:num)) lh_shared_method
          (if i = 2 then ((if p = 1 then 1 else 0),xs) else (i,TL xs)))`;
  lh_check "LH_SHARED_ANSWERS" LH_SHARED_ANSWERS
    `(!xs:A list. lh_answer lh_shared_rules (\w. (:num)) lh_shared_method (2,xs) =
           (if xs = [] then 121 else 343))`;
  lh_check "LH_NESTED_BLOCKED" LH_NESTED_BLOCKED
    `!k:num->A->bool v d a b i ts j n labels t f x.
       oc_sizes k /\ v d a = lh_top k /\ v (lh_push (lh_star k) d) b = lh_bot k
       ==> ~(lh_el k (v d a) = {}) /\
           lh_ports k v d [lh_branch i [a;b] ts] j x = {} /\
           lh_first_view k v d labels n t [lh_branch i [a;b] ts] = lh_top k /\
           lh_assemble k v d [lh_branch i [a;b] ts] j x f F = [lh_star k]`;
  lh_check "LH_SHARED_VISIT" LH_SHARED_VISIT
    `!e p q fs us i j x.
       (@gs. lh_older e i gs) = fs /\ lh_older e i fs /\ LENGTH (lh_pars (HD fs)) = 1
       ==> MAP lh_hit_key (FST (lh_visit e [j] p q 0 i us
            [lh_apply (lh_const_tm j []) x] [lh_apply (lh_const_tm j []) x])) =
           [lh_nested fs us [lh_apply (lh_const_tm j []) x]]`;
  lh_check "LH_SHARED_ROUTE" LH_SHARED_ROUTE
    `!fs us i a x xs:A list.
       let arg = \y. lh_apply (lh_const_tm i []) y in
       let key = \y. lh_nested fs us [arg y] in
       let keys = [key x; key (lh_apply (lh_lam_tm a (lh_var 0)) x); key x] in
       let route = \j. (if EL j keys = HD (lh_firsts keys) then 0 else 1) in
       LENGTH (lh_firsts keys) = 2 /\
       MAP (lh_input_at lh_shared_rules (2,xs)) [0;1;2] =
         MAP (\j. route j,xs) [0;1;2]`;;
