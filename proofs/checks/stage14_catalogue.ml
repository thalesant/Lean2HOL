(* Audit all results and compare every lemma with its expected conclusion. *)
let () =
  let results =
    [LH_VISIT_NONEMPTY; LH_WALK_NONEMPTY; LH_KEY_NONEMPTY;
     LH_REAL_PREFIX; LH_RECORD_RANK; LH_RANK_ZERO;
     LH_NAMED_CONS; LH_RANK_POSITION; LH_RANK_PAST;
     LH_RANK_BLOCK; LH_SPARE; LH_SPARE_BOUND;
     LH_RANK_NAMES; LH_IN_RANK_NAMES; LH_RANK_CUT;
     LH_CALL_RANK; LH_CALL_MASK; LH_CALL_RANK_CUT;
     LH_TELESCOPE_TO_PROP; LH_HEADER_TO_PROP; LH_ROOT_TO_PROP;
     LH_EARLIER_PATH; LH_HISTORY_PATH; LH_TYPED_COPY;
     LH_CATALOGUE_CALL; LH_CATALOGUE_PREFIX; LH_CATALOGUE_DOMAIN;
     LH_CALL_INJECTIVE; LH_NO_PAD_HEAD; LH_CATALOGUE_COVER;
     LH_CATALOGUE_REAL; LH_HISTORY_CATALOGUE] in
  if List.length results <> 32 || List.length (List.sort_uniq compare results) <> 32
  then failwith "Stage 14 catalogue inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 catalogue result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_VISIT_NONEMPTY" LH_VISIT_NONEMPTY
    `!e s p q d f us xs ys t.
    MEM t (FST (lh_visit e s p q d f us xs ys))
    ==> !gs vs qs. lh_hit_key t = lh_nested gs vs qs ==> ~(qs = [])`;
  lh_check "LH_WALK_NONEMPTY" LH_WALK_NONEMPTY
    `!a e s p q d xs ys t.
    MEM t (FST (lh_walk e s p q d xs ys a))
    ==> !gs vs qs. lh_hit_key t = lh_nested gs vs qs ==> ~(qs = [])`;
  lh_check "LH_KEY_NONEMPTY" LH_KEY_NONEMPTY
    `!e s p q fs ps keys hits gs us qs.
    lh_discovery e s p q fs ps keys hits /\ MEM (lh_nested gs us qs) keys
    ==> ~(qs = [])`;
  lh_check "LH_REAL_PREFIX" LH_REAL_PREFIX
    `!e m r bound gs keys hits wide vs packs out q roots bundles i.
    lh_install e m r bound gs keys hits wide vs packs out /\
    lh_renaming e m gs (lh_pars (HD gs)) keys hits wide q roots bundles /\
    i < LENGTH wide /\ LENGTH gs <= i
    ==> ~(lh_fixed_args (EL i vs) = []) /\
        ?fs. MEM (lh_nested fs (lh_levels (EL i vs)) (lh_fixed_args (EL i vs))) keys /\
             MEM (lh_owner (EL i vs)) fs`;
  lh_check "LH_RANK_ZERO" LH_RANK_ZERO
    `!l e c. lh_named (lh_record_run e l) c <=>
            lh_named e c \/ ~(lh_record_rank l c = 0)`;
  lh_check "LH_NAMED_CONS" LH_NAMED_CONS
    `!h t c. lh_named (lh_record_run [] (CONS h t)) c <=>
    lh_named (lh_contribution h) c \/ lh_named (lh_record_run [] t) c`;
  lh_check "LH_RANK_POSITION" LH_RANK_POSITION
    `!xs a ys c.
    ~lh_named (lh_record_run [] xs) c /\ lh_named (lh_contribution a) c
    ==> lh_record_rank (APPEND xs (CONS a ys)) c = SUC (LENGTH xs)`;
  lh_check "LH_RANK_PAST" LH_RANK_PAST
    `!xs ys c. lh_named (lh_record_run [] xs) c ==>
       lh_record_rank (APPEND xs ys) c <= LENGTH xs`;
  lh_check "LH_RANK_BLOCK" LH_RANK_BLOCK
    `!xs a ys cap n fs ks hits wide vs packs f.
    lh_program lh_catalog cap [] (APPEND xs (CONS a ys)) /\
    FST a = lh_inductives n fs ks hits wide vs packs /\ MEM f fs
    ==> lh_record_rank (APPEND xs (CONS a ys)) (lh_name f) = SUC (LENGTH xs)`;
  lh_check "LH_SPARE_BOUND" LH_SPARE_BOUND
    `!e c. lh_named e c ==> c < lh_spare e`;
  lh_check "LH_IN_RANK_NAMES" LH_IN_RANK_NAMES
    `!l j c. MEM c (lh_rank_names l j) <=>
        lh_named (lh_record_run [] l) c /\ lh_record_rank l j <= lh_record_rank l c`;
  lh_check "LH_RANK_CUT" LH_RANK_CUT
    `!xs a ys cap n fs ks hits wide vs packs f.
    let l = APPEND xs (CONS a ys) in
    lh_program lh_catalog cap [] l /\
    FST a = lh_inductives n fs ks hits wide vs packs /\ MEM f fs
    ==> (!c. ~MEM c (lh_rank_names l (lh_name f)) ==> lh_record_rank l c < lh_record_rank l (lh_name f)) /\
        (!c. lh_named (lh_record_run [] xs) c ==> ~MEM c (lh_rank_names l (lh_name f))) /\
        (!g. MEM g fs ==> MEM (lh_name g) (lh_rank_names l (lh_name f)))`;
  lh_check "LH_CALL_RANK_CUT" LH_CALL_RANK_CUT
    `!xs a ys cap n fs ks hits wide vs packs f gs.
    let l = APPEND xs (CONS a ys) in
    let rank = lh_call_rank l gs and names = lh_call_mask l gs (lh_name f) in
    lh_program lh_catalog cap [] l /\ lh_fresh (lh_record_run [] l) (lh_names gs) /\
    FST a = lh_inductives n fs ks hits wide vs packs /\ MEM f fs
    ==> (!c. ~MEM c names ==> rank c < rank (lh_name f)) /\
        (!c. lh_named (lh_record_run [] xs) c ==> ~MEM c names) /\
        (!g. MEM g fs ==> MEM (lh_name g) names) /\
        (!c. MEM c (lh_names gs) ==> MEM c names)`;
  lh_check "LH_TELESCOPE_TO_PROP" LH_TELESCOPE_TO_PROP
    `!es k:num->A->bool w e m r cap g z j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es /\
    (!d. lh_fits k w r (APPEND g es) d ==> lh_el k (lh_eval k w r d z) = lh_class k 0) /\
    (!d. lh_fits k w r (APPEND g es) d ==> lh_eval k w r d z IN lh_class k j)
    ==> !d xs u y. lh_fits k w r g d /\ lh_walk_fields k w r d es xs u /\
       y IN lh_el k (lh_eval k w r d (lh_close es z))
       ==> lh_to_prop k y xs`;
  lh_check "LH_HEADER_TO_PROP" LH_HEADER_TO_PROP
    `!k:num->A->bool y old m b cap fs ps h f xs d js z.
    oc_sizes k /\ lh_live k old y /\ lh_check_families old m b cap fs ps h /\
    MEM f fs /\ lh_leval b h = 0 /\
    lh_walk_fields k y b (\j. lh_star k) (lh_pars f) xs d /\
    lh_index_spine k (lh_eval k y b) d (lh_indices f) js /\
    z IN lh_el k (lh_eval k y b (\j. lh_star k) (lh_header f))
    ==> lh_to_prop k z (APPEND xs js)`;
  lh_check "LH_ROOT_TO_PROP" LH_ROOT_TO_PROP
    `!k:num->A->bool y old m b cap fs keys hits wide vs packs out w f xs d js.
    let v = lh_root_table k y old m b cap fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs in
    oc_sizes k /\ lh_live k old y /\ lh_indexed old /\
    lh_install old m b cap fs keys hits wide vs packs out /\
    lh_agrees (lh_vocab (APPEND old (lh_permit b (lh_headers m fs)))) v w /\
    MEM f fs /\ lh_leval b (lh_height (HD fs)) = 0 /\
    lh_walk_fields k y b (\j. lh_star k) (lh_pars f) xs d /\
    lh_index_spine k (lh_eval k y b) d (lh_indices f) js
    ==> lh_to_prop k (w (lh_global (lh_name f) (list_of_seq b m)) []) (APPEND xs js)`;
  lh_check "LH_EARLIER_PATH" LH_EARLIER_PATH
    `!k:num->A->bool raw next cap xs a ys fs w sigs m r bound ps h us qs d f js.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab (lh_record_run [] l)) (lh_prefix_table k raw handler l) w /\
    lh_same_keys (lh_record_run [] l) sigs /\ lh_prepared sigs /\
    lh_owner_at k w r ps d fs us qs old y a /\
    (!g. MEM g fs ==> lh_k52 sigs m r bound ps us qs g) /\
    MEM f fs /\ lh_q1 r h (lh_special ps us qs f) /\ lh_leval r h = 0 /\
    lh_index_spine k (lh_eval k w r) d (lh_indices (lh_special ps us qs f)) js
    ==> lh_to_prop k (lh_eval k w r d (lh_const_tm (lh_name f) us))
          (APPEND (MAP (lh_eval k w r d) qs) js)`;
  lh_check "LH_HISTORY_PATH" LH_HISTORY_PATH
    `!k:num->A->bool raw next cap l fs w sigs m r bound ps h us qs d f js.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let level = lh_leval r h in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab e) (lh_prefix_table k raw handler l) w /\
    lh_same_keys e sigs /\ lh_live k sigs w /\
    lh_fits k w r ps d /\ lh_copy_guards e sigs m r bound ps h (lh_nested fs us qs) /\
    MEM f fs /\ level = 0 /\
    lh_index_spine k (lh_eval k w r) d (lh_indices (lh_special ps us qs f)) js
    ==> lh_to_prop k (lh_eval k w r d (lh_const_tm (lh_name f) us))
          (APPEND (MAP (lh_eval k w r d) qs) js)`;
  lh_check "LH_TYPED_COPY" LH_TYPED_COPY
    `!k:num->A->bool raw next cap l w m r bound gs keys hits wide vs packs out q roots bundles d z.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let y = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD gs) and h = lh_height (HD gs) and a = EL (FST z) vs in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab e) y w /\ lh_live k (APPEND e (lh_permit r (lh_headers m gs))) w /\
    lh_fits k w r ps d /\ lh_leval r h = 0 /\
    lh_install e m r bound gs keys hits wide vs packs out /\
    lh_renaming e m gs ps keys hits wide q roots bundles /\
    lh_index_domain k y r d wide z /\ LENGTH gs <= FST z
    ==> lh_to_prop k (lh_eval k w r d (lh_const_tm (lh_name (lh_owner a)) (lh_levels a)))
         (APPEND (MAP (lh_eval k w r d) (lh_fixed_args a)) (SND z))`;
  lh_check "LH_CALL_INJECTIVE" LH_CALL_INJECTIVE
    `!f us qs g ts xs. lh_call f us qs = lh_call g ts xs <=>
                     f = g /\ us = ts /\ qs = xs`;
  lh_check "LH_NO_PAD_HEAD" LH_NO_PAD_HEAD
    `!e wide vs i f us qs s.
    lh_named e f /\ lh_catalogue_prefix e wide vs i = lh_sub s (lh_call f us qs)
    ==> i < LENGTH wide /\ lh_catalogue_call vs i = lh_call f us (MAP (lh_sub s) qs)`;
  lh_check "LH_CATALOGUE_COVER" LH_CATALOGUE_COVER
    `!k:num->A->bool y r d wide c:num->bool z.
    lh_index_domain k y r d wide z /\ c (FST z)
    ==> c (FST z) /\ SND z IN lh_catalogue_domain k y r d wide (FST z)`;
  lh_check "LH_CATALOGUE_REAL" LH_CATALOGUE_REAL
    `!k:num->A->bool raw next cap l w m r bound gs keys hits wide vs packs out q roots bundles d.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let y = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD gs) and h = lh_height (HD gs) in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab e) y w /\ lh_live k (APPEND e (lh_permit r (lh_headers m gs))) w /\
    lh_fits k w r ps d /\ lh_leval r h = 0 /\
    lh_install e m r bound gs keys hits wide vs packs out /\
    lh_renaming e m gs ps keys hits wide q roots bundles
    ==> lh_catalogue k (lh_eval k w r d) (\i. ~(i < LENGTH gs))
          (lh_catalogue_prefix e wide vs) (lh_catalogue_domain k y r d wide)`;
  lh_check "LH_HISTORY_CATALOGUE" LH_HISTORY_CATALOGUE
    `!k:num->A->bool raw next cap l m r bound gs keys hits wide vs packs out q roots bundles xs d.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let y = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD gs) and h = lh_height (HD gs) in
    let w = lh_comparison_table k y e m r bound gs wide ps h vs keys q in
    lh_prefix_ready k raw handler cap l /\
    lh_install e m r bound gs keys hits wide vs packs out /\
    lh_renaming e m gs ps keys hits wide q roots bundles /\
    lh_walk_fields k y r (\j. lh_star k) ps xs d /\ lh_leval r h = 0
    ==> lh_catalogue k (lh_eval k w r d) (\i. ~(i < LENGTH gs))
          (lh_catalogue_prefix e wide vs) (lh_catalogue_domain k y r d wide)`;;
