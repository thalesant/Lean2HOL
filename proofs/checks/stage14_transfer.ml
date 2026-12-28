(* Audit every closed result and compare each proved statement. *)
let () =
  let results =
    [LH_CTOR_MEANING; LH_CTOR_MEANINGS; LH_PARALLEL_FIRST; LH_PARALLEL_MEANING; LH_PAIRED_MAP;
     LH_LOCAL_ROW; LH_AT_LOCAL; LH_LOCAL_CASES; LH_LOCAL_LAWS; LH_LOCAL_LAWS_EQ;
     LH_LOCAL_TRANSFER; LH_PAIR_LEFT; LH_FAMILY_BY_NAME; LH_COPY_MEMBER; LH_COPY_MATCH;
     LH_BLOCK_SOURCES; LH_SOURCES_APPEND; LH_SOURCES_INSTALL; LH_SOURCES_TX;
     LH_SOURCES_EXTEND; LH_SOURCES_HISTORY; LH_SOURCES_EMPTY; LH_EARLIER_BINDERS;
     LH_MAP_PAIR_LEFT; LH_SPECIAL_CTORS; LH_COPY_MEANINGS; LH_ROOT_MATCH;
     LH_EXPANDED_CTORS; LH_ROOT_MEANINGS; LH_OWNER_MEANINGS; LH_TRANSFER_COPIES;
     LH_SPINE_READS; LH_CLOSE_PARALLEL; LH_CTOR_STABLE; LH_MEANINGS_STABLE;
     LH_LATER_MEANINGS; LH_LATER_AT; LH_PUBLISHED_LAWS; LH_FAMILY_TRANSFER] in
  if List.length results <> 39 || List.length (List.sort_uniq compare results) <> 39
  then failwith "Stage 14 transfer inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 transfer result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PARALLEL_FIRST" LH_PARALLEL_FIRST
    `!zs k:num->A->bool w r d w' r' u bs f:(num->A)->B g.
    lh_parallel k w r d zs w' r' u bs f g ==>
    !n. lh_written_view k w r d n zs = lh_written_view k w' r' u n bs`;
  lh_check "LH_PARALLEL_MEANING" LH_PARALLEL_MEANING
    `!k:num->A->bool w r d a w' r' u b.
    lh_parallel k w r d (lh_fields a) w' r' u (lh_fields b)
      (\v. MAP (lh_eval k w r v) (lh_results a))
      (\v. MAP (lh_eval k w' r' v) (lh_results b))
    ==> lh_ctor_meaning k w r d a = lh_ctor_meaning k w' r' u b`;
  lh_check "LH_PAIRED_MAP" LH_PAIRED_MAP
    `!xs:A list ys:B list p f:A->C g:B->C.
    ALL2 p xs ys /\ (!x y. MEM x xs /\ MEM y ys /\ p x y ==> f x = g y)
    ==> MAP f xs = MAP g ys`;
  lh_check "LH_LOCAL_ROW" LH_LOCAL_ROW
    `!wide vs i j.
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\
    i < LENGTH wide /\ j < LENGTH (lh_ctors (EL i wide))
    ==> ?z. lh_row_at vs i z j`;
  lh_check "LH_AT_LOCAL" LH_AT_LOCAL
    `!k:num->A->bool v r d wide vs i z j js ys.
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ lh_row_at vs i z j
    ==> z IN lh_row_range vs /\ lh_row_tag vs z = j /\
        j < LENGTH (lh_ctor_meanings k v r d (EL i wide)) /\
        (lh_written_at k v r d wide vs (i,js) z ys <=>
         SND (EL j (lh_ctor_meanings k v r d (EL i wide))) js ys)`;
  lh_check "LH_LOCAL_CASES" LH_LOCAL_CASES
    `!k:num->A->bool v r d wide vs i js ys j.
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ i < LENGTH wide
    ==> ((?z. z IN lh_row_range vs /\ lh_row_tag vs z = j /\
              lh_written_at k v r d wide vs (i,js) z ys) <=>
         j < LENGTH (lh_ctor_meanings k v r d (EL i wide)) /\
         SND (EL j (lh_ctor_meanings k v r d (EL i wide))) js ys)`;
  lh_check "LH_LOCAL_LAWS_EQ" LH_LOCAL_LAWS_EQ
    `!k:num->A->bool v r d wide vs h b args q code t.
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ FST q < LENGTH wide
    ==> (lh_local_laws k h (b (FST q)) (args (FST q)) (SND q)
           (lh_ctor_meanings k v r d (EL (FST q) wide)) (code q) (\n. t n q) <=>
         lh_track k h (b (FST q)) (lh_original_desc k h b args q) (\n. t n q) (code q) /\
         lh_written_steps k v r d wide h b t q /\
         lh_written_cases k v r d wide vs b code t q)`;
  lh_check "LH_LOCAL_TRANSFER" LH_LOCAL_TRANSFER
    `!k:num->A->bool v r d wide vs i js u s z old views j h b args code t B other result p.
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ i < LENGTH wide /\
    MAP lh_outline old = MAP (lh_outline o lh_spec) views /\ j < LENGTH old /\
    lh_ctor_meanings k u s z (EL j old) = lh_ctor_meanings k v r d (EL i wide) /\
    B j = b i /\ other j = args i /\ result (j,js) = code (i,js) /\
    (!n. p n (j,js) = t n (i,js)) /\
    lh_track k h (B j) (lh_original_desc k h B other (j,js)) (\n. p n (j,js)) (result (j,js)) /\
    lh_written_steps k u s z old h B p (j,js) /\
    lh_written_cases k u s z old views B result p (j,js)
    ==> lh_track k h (b i) (lh_original_desc k h b args (i,js)) (\n. t n (i,js)) (code (i,js)) /\
        lh_written_steps k v r d wide h b t (i,js) /\
        lh_written_cases k v r d wide vs b code t (i,js)`;
  lh_check "LH_PAIR_LEFT" LH_PAIR_LEFT
    `!xs:A list ys:B list p x.
    ALL2 p xs ys /\ MEM x xs ==> ?y. MEM y ys /\ p x y`;
  lh_check "LH_FAMILY_BY_NAME" LH_FAMILY_BY_NAME
    `!e wide a b. lh_fresh e (lh_names wide) /\ MEM a wide /\ MEM b wide /\
     lh_name a = lh_name b ==> a = b`;
  lh_check "LH_COPY_MEMBER" LH_COPY_MEMBER
    `!e m fs ps ks hits wide q roots bundles gs us qs f.
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs
    ==> ?g. MEM g wide /\
         lh_expand_fam e (MAP lh_name fs) (lh_formals m,LENGTH ps) q (q (lh_nested gs us qs))
          (lh_special ps us qs f) g`;
  lh_check "LH_COPY_MATCH" LH_COPY_MATCH
    `!e m r cap fs ps h ks hits wide vs q roots bundles i.
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_fresh e (lh_names wide) /\ i < LENGTH wide /\ LENGTH fs <= i
    ==> ?gs us qs f.
         lh_address (EL i vs) = (us,qs,f) /\ MEM (lh_nested gs us qs) ks /\ MEM f gs /\
         lh_expand_fam e (MAP lh_name fs) (lh_formals m,LENGTH ps) q (q (lh_nested gs us qs))
          (lh_special ps us qs f) (EL i wide)`;
  lh_check "LH_SOURCES_APPEND" LH_SOURCES_APPEND
    `!e items. lh_block_sources e /\ (!m fs nr. ~MEM (lh_block m fs nr) items)
    ==> lh_block_sources (APPEND e items)`;
  lh_check "LH_SOURCES_INSTALL" LH_SOURCES_INSTALL
    `!e m r cap fs keys hits wide vs packs out.
    lh_block_sources e /\ lh_install e m r cap fs keys hits wide vs packs out
    ==> lh_block_sources out`;
  lh_check "LH_SOURCES_TX" LH_SOURCES_TX
    `!tx catalog e r cap out.
    lh_block_sources e /\ lh_transaction catalog e r cap tx out ==> lh_block_sources out`;
  lh_check "LH_SOURCES_EXTEND" LH_SOURCES_EXTEND
    `!catalog r cap e tx more out. lh_block_sources e /\ lh_extend catalog r cap e tx more out
   ==> lh_block_sources out`;
  lh_check "LH_SOURCES_HISTORY" LH_SOURCES_HISTORY
    `!ds catalog r cap e out. lh_block_sources e /\ lh_history catalog r cap e ds out
    ==> lh_block_sources out`;
  lh_check "LH_SOURCES_EMPTY" LH_SOURCES_EMPTY
    `lh_block_sources []`;
  lh_check "LH_EARLIER_BINDERS" LH_EARLIER_BINDERS
    `!e m r cap fs ps h ks hits wide vs gs us qs f a.
    lh_block_sources e /\ lh_expansion e m r cap fs ps h ks hits wide vs /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs /\ MEM a (lh_ctors f)
    ==> lh_binders (lh_fields a)`;
  lh_check "LH_MAP_PAIR_LEFT" LH_MAP_PAIR_LEFT
    `!xs:A list ys:B list p f:A->C.
    ALL2 p (MAP f xs) ys <=> ALL2 (\x y. p (f x) y) xs ys`;
  lh_check "LH_SPECIAL_CTORS" LH_SPECIAL_CTORS
    `!ps us qs f g e s p q ren.
    lh_expand_fam e s p q ren (lh_special ps us qs f) g ==>
    ALL2 (\a b. lh_expand_ctor e s p q ren (lh_special_ctor ps us qs a) b)
         (lh_ctors f) (lh_ctors g)`;
  lh_check "LH_COPY_MEANINGS" LH_COPY_MEANINGS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_block_sources e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ i < LENGTH wide /\ LENGTH fs <= i
    ==> let a = EL i vs in
        lh_ctor_meanings k u (lh_leval r o lh_actuals (lh_levels a))
          (lh_eval k u r d o lh_feed lh_var (lh_fixed_args a)) (lh_owner a) =
        lh_ctor_meanings k u r d (EL i wide)`;
  lh_check "LH_ROOT_MATCH" LH_ROOT_MATCH
    `!e m fs ps ks hits wide q roots bundles i.
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_fresh e (lh_names wide) /\ i < LENGTH fs ==>
    lh_expand_fam e (MAP lh_name fs) (lh_formals m,LENGTH ps) q I (EL i fs) (EL i wide)`;
  lh_check "LH_EXPANDED_CTORS" LH_EXPANDED_CTORS
    `!f e s p q ren g. lh_expand_fam e s p q ren f g ==>
    ALL2 (lh_expand_ctor e s p q ren) (lh_ctors f) (lh_ctors g)`;
  lh_check "LH_ROOT_MEANINGS" LH_ROOT_MEANINGS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ i < LENGTH fs
    ==> lh_ctor_meanings k u r d (EL i fs) = lh_ctor_meanings k u r d (EL i wide)`;
  lh_check "LH_TRANSFER_COPIES" LH_TRANSFER_COPIES
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs and pub = lh_public_code k u r d vs in
    let args = \i. MAP (lh_eval k v r d) (lh_fixed_args (EL i vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_block_sources e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ 0 < l /\
    (!z. D z /\ LENGTH fs <= FST z ==>
         ?a. lh_local_laws k l (b (FST z)) (args (FST z)) (SND z)
           (lh_owner_meanings k u r d (EL (FST z) vs)) (pub z) a)
    ==> ?t. (!z. D z /\ LENGTH fs <= FST z ==>
         lh_track k l (b (FST z)) (lh_original_desc k l b args z) (\n. t n z) (pub z) /\
         lh_written_steps k u r d wide l b t z /\
         lh_written_cases k u r d wide vs b pub t z)`;
  lh_check "LH_SPINE_READS" LH_SPINE_READS
    `!xs s r f. lh_reads s r (lh_apps f xs) <=>
    lh_reads s r f /\ ALL (lh_reads s r) xs`;
  lh_check "LH_CLOSE_PARALLEL" LH_CLOSE_PARALLEL
    `!ds k:num->A->bool w v r d s t js.
    lh_agrees s w v /\ lh_binders ds /\ lh_reads s r (lh_close ds (lh_apps t js))
    ==> lh_parallel k w r d ds v r d ds
          (\u. MAP (lh_eval k w r u) js) (\u. MAP (lh_eval k v r u) js)`;
  lh_check "LH_CTOR_STABLE" LH_CTOR_STABLE
    `!a k:num->A->bool w v e m r cap fs ps h f d.
    lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_ctor_ok e m r cap fs ps h f a /\ lh_binders (lh_fields a)
    ==> lh_ctor_meaning k w r d a = lh_ctor_meaning k v r d a`;
  lh_check "LH_MEANINGS_STABLE" LH_MEANINGS_STABLE
    `!k:num->A->bool v y e m r cap fs ps h f d.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) v y /\
    lh_check_families e m r cap fs ps h /\ MEM f fs
    ==> lh_ctor_meanings k v r d f = lh_ctor_meanings k y r d f`;
  lh_check "LH_LATER_MEANINGS" LH_LATER_MEANINGS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i y.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ i < LENGTH fs /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
    ==> lh_ctor_meanings k y r d (EL i fs) = lh_ctor_meanings k u r d (EL i wide)`;
  lh_check "LH_LATER_AT" LH_LATER_AT
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i js y.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs and pub = lh_public_code k u r d vs in
    let args = \i. MAP (lh_eval k v r d) (lh_fixed_args (EL i vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    i < LENGTH fs /\ lh_index_domain k w r d fs (i,js) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
    ==> D (i,js) /\ b i = lh_family k (lh_name (EL i fs)) (list_of_seq r m) 0 l /\
        args i = xs /\
        pub (i,js) = lh_run_args k (y (lh_global (lh_name (EL i fs)) (list_of_seq r m)) []) (APPEND xs js)`;
  lh_check "LH_PUBLISHED_LAWS" LH_PUBLISHED_LAWS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d t.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs and pub = lh_public_code k u r d vs in
    let args = \i. MAP (lh_eval k v r d) (lh_fixed_args (EL i vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ 0 < l /\
    (!z. D z ==>
         lh_track k l (b (FST z)) (lh_original_desc k l b args z) (\n. t n z) (pub z) /\
         lh_written_steps k u r d wide l b t z /\
         lh_written_cases k u r d wide vs b pub t z)
    ==> (!i js y.
    i < LENGTH fs /\ lh_index_domain k w r d fs (i,js) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
       ==> ?a. lh_local_laws k l (lh_family k (lh_name (EL i fs)) (list_of_seq r m) 0 l)
            xs js (lh_ctor_meanings k y r d (EL i fs))
            (lh_run_args k (y (lh_global (lh_name (EL i fs)) (list_of_seq r m)) []) (APPEND xs js)) a)`;
  lh_check "LH_FAMILY_TRANSFER" LH_FAMILY_TRANSFER
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs and pub = lh_public_code k u r d vs in
    let args = \i. MAP (lh_eval k v r d) (lh_fixed_args (EL i vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_block_sources e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ 0 < l /\
    (!z. D z /\ LENGTH fs <= FST z ==>
         ?a. lh_local_laws k l (b (FST z)) (args (FST z)) (SND z)
           (lh_owner_meanings k u r d (EL (FST z) vs)) (pub z) a)
    ==> (!z. D z ==> lh_descriptor_code k w v e m r cap wide ps h vs d z = pub z) /\
    (!i js y.
    i < LENGTH fs /\ lh_index_domain k w r d fs (i,js) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
       ==> ?a. lh_local_laws k l (lh_family k (lh_name (EL i fs)) (list_of_seq r m) 0 l)
            xs js (lh_ctor_meanings k y r d (EL i fs))
            (lh_run_args k (y (lh_global (lh_name (EL i fs)) (list_of_seq r m)) []) (APPEND xs js)) a)`;;
