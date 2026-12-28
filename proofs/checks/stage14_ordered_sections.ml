(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_MOTIVE_CODE; LH_ENUM_TAIL; LH_CHILD_TAIL;
     LH_CHILD_ORDER; LH_BRANCH_READ; LH_BRANCH_ANSWERS;
     LH_FIELD_POSITION; LH_INPUT_TARGET; LH_FIELD_COUNT;
     LH_POSITION_SECTION; LH_FIELD_SECTION; LH_NUMBERED_WALK;
     LH_HYPOTHESIS_WALK] in
  if List.length results <> 13 || List.length (List.sort_uniq compare results) <> 13
  then failwith "stage 14 ordered_sections inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 ordered_sections result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ENUM_TAIL" LH_ENUM_TAIL
    `!z:A zs. lh_enum (CONS z zs) = CONS 0 (MAP SUC (lh_enum zs))`;
  lh_check "LH_CHILD_TAIL" LH_CHILD_TAIL
    `!sh ss. lh_children (CONS sh ss) =
    if sh = lh_plain then MAP SUC (lh_children ss)
    else CONS 0 (MAP SUC (lh_children ss))`;
  lh_check "LH_CHILD_ORDER" LH_CHILD_ORDER
    `!zs k:num->A->bool v e m r cap p q fs ps h g c u own js ss slots rs d x j a.
    lh_field_trace e m r cap p q fs ps h g c u own js zs ss slots rs
    ==> LENGTH (lh_assemble k v d slots j x a T) = LENGTH (lh_children ss) /\
        !l. l < LENGTH (lh_children ss) ==>
            let n = EL l (lh_children ss) in
            ?z i ds ts. lh_branch_at k d slots x n z i ds ts /\
              EL l (lh_assemble k v d slots j x a T) =
              lh_curry_inputs k v z ds (a o lh_pair k (lh_nat k (j+n)))`;
  lh_check "LH_BRANCH_READ" LH_BRANCH_READ
    `!slots k:num->A->bool d x n u i es ts y j ys.
    oc_sizes k /\ lh_branch_at k d slots x n u i es ts /\
    lh_valid k y /\ n < LENGTH ys
    ==> lh_child_at k slots j ys (lh_pair k (lh_nat k (j+n)) y) =
        lh_read_inputs k es (EL n ys) y`;
  lh_check "LH_BRANCH_ANSWERS" LH_BRANCH_ANSWERS
    `!k:num->A->bool w r d slots x n u i es ts ys ls f a l j.
    let v = lh_eval k w r in
    let b = lh_child_code k w r u es ts (EL i ls) (EL n ys) in
    oc_sizes k /\ lh_branch_at k d slots x n u i es ts /\ n < LENGTH ys /\
    lh_bounded k v l u es /\
    (!y. y IN lh_ports k v d slots 0 x ==>
         lh_child_at k slots 0 ys y = f y /\
         lh_motive_code k ls (lh_port_target k v d slots 0 x y) (f y) IN lh_class k j /\
         a y IN lh_el k (lh_motive_code k ls (lh_port_target k v d slots 0 x y) (f y)))
    ==> !t. t IN lh_samples k v u es ==>
        b t IN lh_class k j /\ (a o lh_pair k (lh_nat k n)) t IN lh_el k (b t)`;
  lh_check "LH_FIELD_POSITION" LH_FIELD_POSITION
    `!ys:A list d n. n < LENGTH ys ==>
    ?xs tail. ys = APPEND xs (CONS (EL n ys) tail) /\ LENGTH xs = n /\
              lh_before_field d ys n = lh_row_values d xs`;
  lh_check "LH_INPUT_TARGET" LH_INPUT_TARGET
    `!bs e m r cap p q fs ps h g c u f i js ds ts.
    lh_input_trace e m r cap p q fs ps h g c u f bs i js ds ts
    ==> i < LENGTH fs`;
  lh_check "LH_FIELD_COUNT" LH_FIELD_COUNT
    `!zs e m r cap p q fs ps h g c u i js ss slots rs.
    lh_field_trace e m r cap p q fs ps h g c u i js zs ss slots rs
    ==> LENGTH ss = LENGTH zs`;
  lh_check "LH_POSITION_SECTION" LH_POSITION_SECTION
    `!k:num->A->bool w y e m r cap fs rho ps h g c u f es ts d ls ys n ih s j a.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let p = lh_before_field d ys n in
    let q = lh_row_values d (APPEND (APPEND ls ys) ih) in
    let b = lh_child_code k w r (p o u) es ts (EL (lh_target s) ls) (EL n ys) in
    let samples = lh_samples k (lh_eval k w r) (p o u) es in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_fits k w r g p /\ lh_fits k w r c (p o u) /\
    lh_input_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
       fs ps h g c u f (lh_inputs s) (lh_target s) (lh_child_args s) es ts /\
    n < LENGTH ys /\ LENGTH fs <= LENGTH ls /\
    (!t. t IN samples ==> b t IN lh_class k j /\ a t IN lh_el k (b t))
    ==> lh_curry_inputs k (lh_eval k w r) (p o u) es a IN
        lh_el k (lh_eval k y rho q (lh_ih (LENGTH ls) (LENGTH ys + LENGTH ih) n s))`;
  lh_check "LH_FIELD_SECTION" LH_FIELD_SECTION
    `!zs k:num->A->bool w y e m r cap fs rho ps h g c u own js ss slots rs d ys endd
         x n z i es ts ls ih f a j.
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
    (!p. p IN lh_ports k v (d o u) slots 0 x ==>
       lh_child_at k slots 0 ys p = f p /\
       lh_motive_code k ls (lh_port_target k v (d o u) slots 0 x p) (f p) IN lh_class k j /\
       a p IN lh_el k (lh_motive_code k ls (lh_port_target k v (d o u) slots 0 x p) (f p)))
    ==> lh_curry_inputs k v z es (a o lh_pair k (lh_nat k n)) IN
        lh_el k (lh_eval k y rho (lh_row_values d (APPEND (APPEND ls ys) ih))
          (lh_ih (LENGTH ls) (LENGTH ss + LENGTH ih) n (EL n ss)))`;
  lh_check "LH_NUMBERED_WALK" LH_NUMBERED_WALK
    `!n k:num->A->bool y rho q ts hs.
    n <= LENGTH hs /\
    (!l ih. l < n /\ LENGTH ih = l ==>
       EL l hs IN lh_el k (lh_eval k y rho (lh_row_values q ih) (ts l)))
    ==> let xs = list_of_seq (\l. EL l hs) n in
        lh_walk_fields k y rho q (list_of_seq (\l. lh_assume (ts l)) n) xs
          (lh_row_values q xs)`;
  lh_check "LH_HYPOTHESIS_WALK" LH_HYPOTHESIS_WALK
    `!zs k:num->A->bool w y e m r cap fs rho ps h g c u own js ss slots rs d ys endd
         x ls f a j.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let v = lh_eval k w r in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders g /\ lh_fits k w r g d /\ lh_fits k w r c (d o u) /\
    lh_walk_fields k w r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
      fs ps h g c u own js zs ss slots rs /\
    lh_match_given k slots x ys /\
    LENGTH fs <= LENGTH ls /\
    (!p. p IN lh_ports k v (d o u) slots 0 x ==>
       lh_child_at k slots 0 ys p = f p /\
       lh_motive_code k ls (lh_port_target k v (d o u) slots 0 x p) (f p) IN lh_class k j /\
       a p IN lh_el k (lh_motive_code k ls (lh_port_target k v (d o u) slots 0 x p) (f p)))
    ==> let hs = lh_assemble k v (d o u) slots 0 x a T in
        let ts = lh_children ss in
        let q = lh_row_values d (APPEND ls ys) in
        LENGTH hs = LENGTH ts /\
        lh_walk_fields k y rho q
          (list_of_seq (\l. lh_assume
            (lh_ih (LENGTH ls) (LENGTH ss + l) (EL l ts) (EL (EL l ts) ss))) (LENGTH ts))
          hs (lh_row_values q hs)`;;
