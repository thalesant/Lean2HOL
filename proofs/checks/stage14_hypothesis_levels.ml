(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_CHILD_PRODUCT; LH_BRANCH_TEST; LH_BRANCH_LEVEL;
     LH_BRANCH_MOTIVE; LH_POSITION_PRODUCT; LH_FIELD_LEVEL;
     LH_HYPOTHESIS_LEVELS] in
  if List.length results <> 7 || List.length (List.sort_uniq compare results) <> 7
  then failwith "stage 14 hypothesis_levels inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 hypothesis_levels result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_CHILD_PRODUCT" LH_CHILD_PRODUCT
    `!k:num->A->bool w r u ds ts y rho d ls xs x tail s.
    let p = lh_row_values d xs in
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    let n = LENGTH xs + LENGTH (CONS x tail) in
    let b = lh_child_code k w r u ds ts (EL (lh_target s) ls) x in
    oc_sizes k /\ lh_target s < LENGTH ls /\
    lh_input_types k (lh_eval k w r) u ds b /\
    lh_parallel k w r u (MAP lh_assume ds) y rho p (lh_inputs s)
      (\z. MAP (lh_eval k w r z) ts) (\z. MAP (lh_eval k y rho z) (lh_child_args s))
    ==> lh_eval k y rho q (lh_ih (LENGTH ls) n (LENGTH xs) s) =
        lh_input_product k (lh_eval k w r) u ds b`;
  lh_check "LH_BRANCH_TEST" LH_BRANCH_TEST
    `!k:num->A->bool w r d slots x n u i es ts ys ls f l (P:A->A->bool).
    let v = lh_eval k w r in
    let b = lh_child_code k w r u es ts (EL i ls) (EL n ys) in
    oc_sizes k /\ lh_branch_at k d slots x n u i es ts /\ n < LENGTH ys /\
    lh_bounded k v l u es /\
    (!y. y IN lh_ports k v d slots 0 x ==>
         lh_child_at k slots 0 ys y = f y /\
         P y (lh_motive_code k ls (lh_port_target k v d slots 0 x y) (f y)))
    ==> !t. t IN lh_samples k v u es ==> P (lh_pair k (lh_nat k n) t) (b t)`;
  lh_check "LH_BRANCH_LEVEL" LH_BRANCH_LEVEL
    `!zs k:num->A->bool w e exp m r cap p fs ps h g c u own js ss slots rs j.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_field_trace exp m r cap p (lh_derives e m r cap) fs ps h g c u own js zs ss slots rs
    ==> !n. ?l. !d x a b z i ds ts t.
      lh_fits k w r c d /\ lh_wired k (lh_eval k w r) d slots a x b /\
      lh_branch_at k d slots x n z i ds ts /\
      (!s. s IN lh_samples k (lh_eval k w r) z ds ==> t s IN lh_class k j)
      ==> lh_input_types k (lh_eval k w r) z ds t /\
          lh_input_product k (lh_eval k w r) z ds t IN lh_class k l`;
  lh_check "LH_BRANCH_MOTIVE" LH_BRANCH_MOTIVE
    `!k:num->A->bool w r d slots x n u i es ts ys ls f l j.
    let v = lh_eval k w r in
    let b = lh_child_code k w r u es ts (EL i ls) (EL n ys) in
    oc_sizes k /\ lh_branch_at k d slots x n u i es ts /\ n < LENGTH ys /\
    lh_bounded k v l u es /\
    (!y. y IN lh_ports k v d slots 0 x ==>
         lh_child_at k slots 0 ys y = f y /\
         lh_motive_code k ls (lh_port_target k v d slots 0 x y) (f y) IN lh_class k j)
    ==> !t. t IN lh_samples k v u es ==>
        b t IN lh_class k j`;
  lh_check "LH_POSITION_PRODUCT" LH_POSITION_PRODUCT
    `!k:num->A->bool w y e m r cap fs rho ps h g c u f es ts d ls ys n ih s.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let p = lh_before_field d ys n in
    let q = lh_row_values d (APPEND (APPEND ls ys) ih) in
    let b = lh_child_code k w r (p o u) es ts (EL (lh_target s) ls) (EL n ys) in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_fits k w r g p /\ lh_fits k w r c (p o u) /\
    lh_input_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
       fs ps h g c u f (lh_inputs s) (lh_target s) (lh_child_args s) es ts /\
    n < LENGTH ys /\ LENGTH fs <= LENGTH ls /\
    lh_input_types k (lh_eval k w r) (p o u) es b
    ==> lh_eval k y rho q (lh_ih (LENGTH ls) (LENGTH ys + LENGTH ih) n s) =
        lh_input_product k (lh_eval k w r) (p o u) es b`;
  lh_check "LH_FIELD_LEVEL" LH_FIELD_LEVEL
    `!zs k:num->A->bool w y e m r cap fs rho ps h g c u own js ss slots rs d ys endd
         x n z i es ts ls ih f j l.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let v = lh_eval k w r in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders g /\ lh_fits k w r g d /\ lh_fits k w r c (d o u) /\
    lh_walk_fields k w r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
      fs ps h g c u own js zs ss slots rs /\
    lh_match_given k slots x ys /\ lh_branch_at k (d o u) slots x n z i es ts /\
    LENGTH fs <= LENGTH ls /\
    (!t. (!s. s IN lh_samples k v z es ==> t s IN lh_class k j)
         ==> lh_input_types k v z es t /\ lh_input_product k v z es t IN lh_class k l) /\
    (!p. p IN lh_ports k v (d o u) slots 0 x ==>
       lh_child_at k slots 0 ys p = f p /\
       lh_motive_code k ls (lh_port_target k v (d o u) slots 0 x p) (f p) IN lh_class k j)
    ==> lh_eval k y rho (lh_row_values d (APPEND (APPEND ls ys) ih))
          (lh_ih (LENGTH ls) (LENGTH ss + LENGTH ih) n (EL n ss)) IN lh_class k l`;
  lh_check "LH_HYPOTHESIS_LEVELS" LH_HYPOTHESIS_LEVELS
    `!zs k:num->A->bool w y e m r cap fs rho ps h g c u own js ss slots rs j.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let v = lh_eval k w r and cs = lh_children ss in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders g /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
      fs ps h g c u own js zs ss slots rs
    ==> ?level. !d ys endd x ls f b.
      lh_fits k w r g d /\ lh_fits k w r c (d o u) /\
      lh_walk_fields k w r d zs ys endd /\ lh_match_given k slots x ys /\
      lh_wired k v (d o u) slots 0 x b /\ LENGTH fs <= LENGTH ls /\
      (!p. p IN lh_ports k v (d o u) slots 0 x ==>
         lh_child_at k slots 0 ys p = f p /\
         lh_motive_code k ls (lh_port_target k v (d o u) slots 0 x p) (f p) IN lh_class k j)
      ==> !l ih. l < LENGTH cs /\ LENGTH ih = l ==>
            lh_eval k y rho (lh_row_values (lh_row_values d (APPEND ls ys)) ih)
              (lh_ih (LENGTH ls) (LENGTH ss + l) (EL l cs) (EL (EL l cs) ss)) IN
            lh_class k (level l)`;;
