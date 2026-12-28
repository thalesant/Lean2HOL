(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_STACK_READ; LH_TWO_FIELDS; LH_TWO_FAMILY;
     LH_TWO_VIEWS; LH_TWO_METHOD; LH_STACK_TAIL;
     LH_STACK_MAJOR; LH_STACK_DROP; LH_STACK_RESPONSE;
     LH_STACK_PAINT; LH_STACK_METHOD; LH_STACK_EMPTY;
     LH_TWO_LAYOUT; LH_TWO_BODY; LH_TWO_OPEN;
     LH_TWO_RETURN; LH_TWO_INDEX_READ; LH_TWO_POINT;
     LH_TWO_INDEX_TEST; LH_TWO_NUMERAL] in
  if List.length results <> 20 || List.length (List.sort_uniq compare results) <> 20
  then failwith "stage 14 slots inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 slots result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_STACK_TAIL" LH_STACK_TAIL
    `!ys xs:A list d i.
    lh_row_values d (APPEND xs ys) (LENGTH ys + i) = lh_row_values d xs i`;
  lh_check "LH_STACK_MAJOR" LH_STACK_MAJOR
    `!d xs:A list z. lh_row_values d (APPEND xs [z]) 0 = z`;
  lh_check "LH_STACK_DROP" LH_STACK_DROP
    `!args ix z d:num->A.
    (\i. lh_row_values d (APPEND args (APPEND ix [z])) (SUC (LENGTH ix) + i)) =
    lh_row_values d args`;
  lh_check "LH_STACK_RESPONSE" LH_STACK_RESPONSE
    `!k:num->A->bool w r N J G j t d p args notes ix obs z xs u.
    LENGTH obs = LENGTH ix ==>
    lh_stack_read k w r N J G (LENGTH ix) j t
      (lh_row_values d (APPEND args (APPEND ix [z])))
      (lh_row_values p (APPEND notes (APPEND obs [lh_build_notes j xs u]))) =
    lh_row_notes k w r N J G (lh_row_values (lh_row_values d args))
        (lh_row_values p notes) t xs u`;
  lh_check "LH_STACK_PAINT" LH_STACK_PAINT
    `!k:num->A->bool w r N J G d h base P g n args args' xs xs' t j ix obs z.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_scope (LENGTH (APPEND args xs)) t /\ LENGTH obs = LENGTH ix /\
    ALL2 (lh_painted P g n) args args' /\ ALL2 (lh_painted P g n) xs xs'
    ==> lh_painted P g n (lh_open_many (APPEND args xs) t)
                         (lh_open_many (APPEND args' xs') t) /\
        lh_stack_read k w r N J G (LENGTH ix) j t
          (lh_row_values (E o lh_var) (APPEND (MAP E args) (APPEND ix [z])))
          (lh_row_values (R o lh_var)
            (APPEND (MAP R args') (APPEND obs [lh_build_notes j (MAP E xs) (lh_vector_notes R xs')]))) =
        R (lh_open_many (APPEND args' xs') t)`;
  lh_check "LH_STACK_METHOD" LH_STACK_METHOD
    `!vs i j q ps ls ix z d:num->A.
    lh_row_at vs i j q /\ LENGTH ls = lh_width vs ==>
    lh_row_values d (APPEND (APPEND ps ls) (APPEND ix [z]))
      (SUC (LENGTH ix) + (LENGTH (lh_rows vs) - SUC j)) =
    EL (LENGTH vs + j) ls`;
  lh_check "LH_STACK_EMPTY" LH_STACK_EMPTY
    `!k:num->A->bool w r N J G j d p z a u.
    lh_stack_read k w r N J G 0 j (lh_var 0)
      (lh_row_values d [a;z]) (lh_row_values p [u;lh_build_notes j [] {}]) = u /\
    (N a ==> lh_mask N a (lh_stack_read k w r N J G 0 j (lh_var 0)
      (lh_row_values d [a;z]) (lh_row_values p [u;lh_build_notes j [] {}])) = {})`;
  lh_check "LH_TWO_LAYOUT" LH_TWO_LAYOUT
    `lh_rows lh_two_views = [(0,0)] /\
   lh_width lh_two_views = 2 /\ lh_pcount lh_two_views = 0 /\
   lh_indices (lh_spec (EL 0 lh_two_views)) = lh_two_fields /\
   lh_row_shapes lh_two_views 0 = [lh_plain;lh_plain] /\
   lh_cname (lh_row_ctor lh_two_views 0) = 1 /\
   lh_children [lh_plain;lh_plain] = []`;
  lh_check "LH_TWO_BODY" LH_TWO_BODY
    `!us peers. lh_row_body us lh_two_views peers 0 =
     lh_apply (lh_apply (lh_var 2) (lh_var 1)) (lh_var 0)`;
  lh_check "LH_TWO_OPEN" LH_TWO_OPEN
    `!m f x y us peers.
    lh_scope (LENGTH (APPEND [m;f] [x;y])) (lh_row_body us lh_two_views peers 0) /\
    lh_open_many (APPEND [m;f] [x;y]) (lh_row_body us lh_two_views peers 0) =
      lh_apply (lh_apply f x) y`;
  lh_check "LH_TWO_RETURN" LH_TWO_RETURN
    `!k:num->A->bool w r J G d h x y.
    let E = lh_eval k w r d and R = lh_notes k w r (\u. F) J G d h in
    E x IN lh_el k (lh_sort k 0) /\ E y IN lh_el k (lh_sort k 0)
    ==> R (lh_apply (lh_apply lh_two_method x) y) = R y`;
  lh_check "LH_TWO_INDEX_READ" LH_TWO_INDEX_READ
    `!k:num->A->bool w r J G d h m x y g z u v.
    let E = lh_eval k w r d and R = lh_notes k w r (\a. F) J G d h in
    let args = [m;lh_two_method] and row = lh_row_body [] lh_two_views [2] 0 in
    E x IN lh_el k (lh_sort k 0) /\ E y IN lh_el k (lh_sort k 0) /\
    E x = w (lh_global g []) [] /\
    ALL2 (lh_painted (\t. t = x) g 0) [x;x] [x;y]
    ==> lh_painted (\t. t = x) g 0 (lh_open_many (APPEND args [x;x]) row)
                                     (lh_apply (lh_apply lh_two_method x) y) /\
        lh_stack_read k w r (\a. F) J G 2 1 row
          (lh_row_values (E o lh_var) (APPEND (MAP E args) [E x;E x;z]))
          (lh_row_values (R o lh_var)
            (APPEND (MAP R args) [u;v;lh_build_notes 1 [E x;E x] (lh_vector_notes R [x;y])])) =
        R y`;
  lh_check "LH_TWO_POINT" LH_TWO_POINT
    `!k:num->A->bool. oc_sizes k ==>
    lh_top k IN lh_el k (lh_sort k 0) /\
    lh_app k (lh_lam k (lh_sort k 0) I) (lh_top k) = lh_top k`;
  lh_check "LH_TWO_INDEX_TEST" LH_TWO_INDEX_TEST
    `!k:num->A->bool m z u v.
    let x = lh_apply (lh_var 0) (lh_var 1) and y = lh_const_tm 3 [] in
    let w = \s (xs:A list). lh_top k
    and G = \s:lh_symbol. if s = lh_global 3 [] then {lh_stop 7 ([]:A list)} else {}
    and d = lh_push (lh_lam k (lh_sort k 0) I) (\i. lh_top k) in
    let E = lh_eval k w I d and R = lh_notes k w I (\a. F) I G d (\i. {}) in
    let args = [m;lh_two_method] in
    oc_sizes k ==>
    E x = E y /\ R x = {} /\ R y = {lh_stop 7 []} /\
    ~(?Q. lh_vector_notes Q [x;x] = lh_vector_notes R [x;y]) /\
    lh_stack_read k w I (\a. F) I G 2 1 (lh_row_body [] lh_two_views [2] 0)
      (lh_row_values (E o lh_var) (APPEND (MAP E args) [E x;E x;z]))
      (lh_row_values (R o lh_var)
        (APPEND (MAP R args) [u;v;lh_build_notes 1 [E x;E x] (lh_vector_notes R [x;y])])) =
    {lh_stop 7 []}`;
  lh_check "LH_TWO_NUMERAL" LH_TWO_NUMERAL
    `!k:num->A->bool w r N J G d h j a b u n x y.
    let f = lh_lam_tm (lh_sort_tm lh_zero)
              (lh_lam_tm (lh_sort_tm lh_zero) (lh_numeral n)) in
    let R = lh_notes k w r N J G d h and E = lh_eval k w r d in
    lh_stack_read k w r N J G 2 1 (lh_row_body [] lh_two_views [2] 0)
       (lh_row_values d [j;E f;a;b;u])
       (lh_row_values h [{};R f;{};{};lh_build_notes 1 [a;b] (lh_vector_notes R [x;y])]) = {}`;;
