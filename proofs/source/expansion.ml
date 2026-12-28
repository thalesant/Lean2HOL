(* A trace keeps every hit, including repeats, in preorder. The group
   key is independent of the selected sibling. The depth and the written
   prefix let us test that dropping the local binders really was legal. *)
let LH_KEY5_INDUCT,LH_KEY5_RECURSION = define_type
 "lh_instance = lh_nested (lh_family list) (lh_level list) (lh_term list)";;

let LH_HIT_INDUCT,LH_HIT_RECURSION = define_type
 "lh_hit = lh_found lh_instance num num (lh_term list)";;

let LH_HIT_KEY = new_recursive_definition LH_HIT_RECURSION
 `!k f d xs. lh_hit_key (lh_found k f d xs) = k`;;

let LH_ABSENT = new_recursive_definition LH_TERM_RECURSION
 `(!s i. lh_absent s (lh_var i) <=> T) /\
  (!s u. lh_absent s (lh_sort_tm u) <=> T) /\
  (!s c us. lh_absent s (lh_const_tm c us) <=> ~MEM c s) /\
  (!s f x. lh_absent s (lh_apply f x) <=> lh_absent s f /\ lh_absent s x) /\
  (!s a b. lh_absent s (lh_lam_tm a b) <=> lh_absent s a /\ lh_absent s b) /\
  (!s a b. lh_absent s (lh_pi_tm a b) <=> lh_absent s a /\ lh_absent s b) /\
  (!s a v b. lh_absent s (lh_let a v b) <=>
      lh_absent s a /\ lh_absent s v /\ lh_absent s b) /\
  (!s c i t. lh_absent s (lh_proj_tm c i t) <=> ~MEM c s /\ lh_absent s t) /\
  (!s j. lh_absent s (lh_numeral j) <=> T) /\
  (!s bs. lh_absent s (lh_string bs) <=> T)`;;

let LH_FIRST_N = new_definition
 `lh_first_n n (xs:A list) = list_of_seq (\i. EL i xs) n`;;

let LH_AFTER = new_definition
 `lh_after n (xs:A list) = list_of_seq (\i. EL (n+i) xs) (LENGTH xs - n)`;;

let LH_OLDER = new_definition
 `lh_older e f fs <=> ?n nr. MEM (lh_block n fs nr) e /\ MEM f (MAP lh_name fs)`;;

let LH_VISIT = new_definition
 `lh_visit e s p rename d f us xs ys =
    let fs = @fs. lh_older e f fs in
    let n = LENGTH (lh_pars (HD fs)) in
    let qs = lh_first_n n xs in
    let k = lh_nested fs us (MAP (lh_rename (\j. j-d)) qs) in
    if lh_older e f fs /\ n <= LENGTH xs /\ ~ALL (lh_absent s) qs
    then ([lh_found k f d qs],
          lh_call (rename k f) (FST p) (APPEND (lh_vars (SND p) d) (lh_after n ys)))
    else ([],lh_call f us ys)`;;

(* xs,ys accumulate original and rewritten arguments of the same spine.
   Reading the operator first visits a nested prefix once, then all of
   its arguments from left to right, including those it will erase. *)
let LH_PAIR_WALK = new_definition
 `lh_pair_walk (c:lh_term->lh_term->lh_term) (a:(lh_hit list)#lh_term) b ys =
    (APPEND (FST a) (FST b),lh_apps (c (SND a) (SND b)) ys)`;;

let LH_WALK = new_recursive_definition LH_TERM_RECURSION
 `(!e s p q d xs ys i. lh_walk e s p q d xs ys (lh_var i) = ([],lh_apps (lh_var i) ys)) /\
  (!e s p q d xs ys u. lh_walk e s p q d xs ys (lh_sort_tm u) = ([],lh_apps (lh_sort_tm u) ys)) /\
  (!e s p q d xs ys f us. lh_walk e s p q d xs ys (lh_const_tm f us) =
     lh_visit e s p q d f us xs ys) /\
  (!e s p q d xs ys f x. lh_walk e s p q d xs ys (lh_apply f x) =
     let b = lh_walk e s p q d [] [] x in
     let a = lh_walk e s p q d (CONS x xs) (CONS (SND b) ys) f in
     (APPEND (FST a) (FST b),SND a)) /\
  (!e s p q d xs ys a b. lh_walk e s p q d xs ys (lh_lam_tm a b) =
     lh_pair_walk lh_lam_tm (lh_walk e s p q d [] [] a)
       (lh_walk e s p q (SUC d) [] [] b) ys) /\
  (!e s p q d xs ys a b. lh_walk e s p q d xs ys (lh_pi_tm a b) =
     lh_pair_walk lh_pi_tm (lh_walk e s p q d [] [] a)
       (lh_walk e s p q (SUC d) [] [] b) ys) /\
  (!e s p q d xs ys a v b. lh_walk e s p q d xs ys (lh_let a v b) =
     let u = lh_walk e s p q d [] [] a and w = lh_walk e s p q d [] [] v
     and t = lh_walk e s p q (SUC d) [] [] b in
     (APPEND (FST u) (APPEND (FST w) (FST t)),
      lh_apps (lh_let (SND u) (SND w) (SND t)) ys)) /\
  (!e s p q d xs ys f i a. lh_walk e s p q d xs ys (lh_proj_tm f i a) =
     let t = lh_walk e s p q d [] [] a in
     (FST t,lh_apps (lh_proj_tm f i (SND t)) ys)) /\
  (!e s p q d xs ys i. lh_walk e s p q d xs ys (lh_numeral i) =
     ([],lh_apps (lh_numeral i) ys)) /\
  (!e s p q d xs ys bs. lh_walk e s p q d xs ys (lh_string bs) =
     ([],lh_apps (lh_string bs) ys))`;;

let LH_SPECIAL_CTOR = new_definition
 `lh_special_ctor ps us qs c =
    let ds = lh_fields c and s = lh_actuals us in
    lh_con (lh_cname c) ps (lh_topen qs (lh_tinst s ds))
      (MAP (lh_sub (ITER (LENGTH ds) lh_lift (lh_feed lh_var qs)) o lh_inst s)
           (lh_results c))`;;

let LH_SPECIAL = new_definition
 `lh_special ps us qs a =
    lh_fam (lh_name a) ps (lh_topen qs (lh_tinst (lh_actuals us) (lh_indices a)))
      (lh_lsub (lh_actuals us) (lh_height a))
      (MAP (lh_special_ctor ps us qs) (lh_ctors a))`;;

let LH_BUNDLE = new_recursive_definition LH_KEY5_RECURSION
 `!ps fs us qs. lh_bundle ps (lh_nested fs us qs) = MAP (lh_special ps us qs) fs`;;

let LH_GOOD_HIT = new_definition
 `lh_good_hit ps t <=>
    ?fs us qs f d xs. t = lh_found (lh_nested fs us qs) f d xs /\
       ALL (lh_scope (LENGTH (ps:lh_entry list))) qs /\ MAP (lh_weaken d) qs = xs`;;

let LH_SCAN = new_definition
 `lh_scan e s p q fs =
    lh_concat_map (\a. lh_concat_map
      (\c. FST (lh_walk e s p q 0 [] [] (lh_close (lh_fields c) (lh_sort_tm lh_zero))))
      (lh_ctors a)) fs`;;

let LH_FIRSTS = new_definition
 `lh_firsts (ks:A list) =
    ITLIST (\k xs. CONS k (FILTER (\j. ~(j = k)) xs)) ks []`;;

(* The prefix test rules out self-supporting islands in the finite list.
   There is no fuel bound. Positions in the trace retain repeated uses. *)
let LH_DISCOVERY = new_definition
 `lh_discovery e s p q fs ps keys hits <=>
    let scan = lh_scan e s p q in
    let trace = \ks. scan (APPEND fs (lh_concat_map (lh_bundle ps) ks)) in
    hits = trace keys /\ ALL (lh_good_hit ps) hits /\
    keys = lh_firsts (MAP lh_hit_key hits) /\
    (!i. i < LENGTH keys ==>
         MEM (EL i keys) (MAP lh_hit_key (trace (lh_first_n i keys))))`;;
