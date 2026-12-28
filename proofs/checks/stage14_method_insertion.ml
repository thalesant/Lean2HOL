(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_STACK_APPEND; LH_STACK_INPUTS; LH_INSERT_VALUES;
     LH_WALK_STACK; LH_WALK_TREN; LH_METHOD_INSERTION;
     LH_ROW_POSITION; LH_STACK_SHIFT; LH_STACK_TOP;
     LH_STACK_VARS; LH_STACK_POS; LH_CHILD_VALUE;
     LH_METHOD_TARGET; LH_IH_TARGET; LH_ANSWER_TARGET;
     LH_ROW_ACTION] in
  if List.length results <> 16 || List.length (List.sort_uniq compare results) <> 16
  then failwith "stage 14 method_insertion inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 method_insertion result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_STACK_APPEND" LH_STACK_APPEND
    `!xs ys d:num->A. lh_row_values d (APPEND xs ys) = lh_row_values (lh_row_values d xs) ys`;
  lh_check "LH_STACK_INPUTS" LH_STACK_INPUTS
    `!zs:A list d f.
    lh_row_values d zs o ITER (LENGTH zs) lh_rup f = lh_row_values (d o f) zs`;
  lh_check "LH_INSERT_VALUES" LH_INSERT_VALUES
    `!d:num->A ls xs tail.
    lh_row_values d (APPEND (APPEND ls xs) tail) o
      lh_insert_prefix (LENGTH ls) (LENGTH xs + LENGTH tail) (LENGTH xs) =
    lh_row_values d xs`;
  lh_check "LH_WALK_STACK" LH_WALK_STACK
    `!es k:num->A->bool w r d xs u. lh_walk_fields k w r d es xs u
    ==> LENGTH xs = LENGTH es /\ u = lh_row_values d xs`;
  lh_check "LH_WALK_TREN" LH_WALK_TREN
    `!es k:num->A->bool w r d f xs.
    lh_walk_fields k w r d (lh_tren f es) xs (lh_row_values d xs) <=>
    lh_walk_fields k w r (d o f) es xs (lh_row_values (d o f) xs)`;
  lh_check "LH_METHOD_INSERTION" LH_METHOD_INSERTION
    `!k:num->A->bool w r d ls xs tail es zs.
    let f = lh_insert_prefix (LENGTH ls) (LENGTH xs + LENGTH tail) (LENGTH xs) in
    let p = lh_row_values d xs and q = lh_row_values d (APPEND (APPEND ls xs) tail) in
    (lh_walk_fields k w r q (lh_tren f es) zs (lh_row_values q zs) <=>
     lh_walk_fields k w r p es zs (lh_row_values p zs)) /\
    lh_row_values q zs o ITER (LENGTH zs) lh_rup f = lh_row_values p zs /\
    (!t. lh_eval k w r (lh_row_values q zs) (lh_rename (ITER (LENGTH zs) lh_rup f) t) =
         lh_eval k w r (lh_row_values p zs) t)`;
  lh_check "LH_ROW_POSITION" LH_ROW_POSITION
    `!k:num->A->bool w r d ls xs x tail zs.
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    lh_eval k w r (lh_row_values q zs)
      (lh_at_pos (LENGTH zs + (LENGTH xs + LENGTH (CONS x tail))) (LENGTH xs)) = x`;
  lh_check "LH_STACK_SHIFT" LH_STACK_SHIFT
    `!d:num->A xs. lh_row_values d xs o (\i. LENGTH xs + i) = d`;
  lh_check "LH_STACK_TOP" LH_STACK_TOP
    `!xs:A list d. REVERSE (list_of_seq (lh_row_values d xs) (LENGTH xs)) = xs`;
  lh_check "LH_STACK_VARS" LH_STACK_VARS
    `!k:num->A->bool w r d xs tail.
    MAP (lh_eval k w r (lh_row_values d (APPEND xs tail)))
        (lh_vars (LENGTH xs) (LENGTH tail)) = xs`;
  lh_check "LH_STACK_POS" LH_STACK_POS
    `!k:num->A->bool w r d xs tail i. i < LENGTH xs ==>
    lh_eval k w r (lh_row_values d (APPEND xs tail))
       (lh_at_pos (LENGTH xs + LENGTH tail) i) = EL i xs`;
  lh_check "LH_CHILD_VALUE" LH_CHILD_VALUE
    `!k:num->A->bool w r d ls xs x tail s zs f.
    let p = lh_row_values d xs in
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    let E = lh_eval k w r (lh_row_values q zs) in
    lh_walk_fields k w r p (lh_inputs s) zs (lh_row_values p zs) ==>
    E (lh_child_body (LENGTH ls) (LENGTH xs + LENGTH (CONS x tail)) (LENGTH xs) s f) =
    lh_app k (lh_run_args k (E f)
       (MAP (lh_eval k w r (lh_row_values p zs)) (lh_child_args s)))
      (lh_run_args k x zs)`;
  lh_check "LH_METHOD_TARGET" LH_METHOD_TARGET
    `!k:num->A->bool w r d ls xs ih vs j.
    let i = FST (EL j (lh_rows vs)) in
    let a = EL i vs and c = lh_row_ctor vs j in
    let q = lh_row_values d (APPEND (APPEND ls xs) ih) in
    i < LENGTH ls /\ LENGTH (lh_fields c) = LENGTH xs ==>
    lh_eval k w r q (lh_method_result vs j (LENGTH ls) (LENGTH ih)) =
    lh_app k
      (lh_run_args k (EL i ls)
        (MAP (lh_eval k w r (lh_row_values d xs)) (lh_results c)))
      (lh_run_args k (w (lh_global (lh_cname c) (MAP (lh_leval r) (lh_levels a))) [])
        (APPEND (MAP (lh_eval k w r d) (lh_fixed_args a)) xs))`;
  lh_check "LH_IH_TARGET" LH_IH_TARGET
    `!k:num->A->bool w r d ls xs x tail s zs.
    let p = lh_row_values d xs in
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    let n = LENGTH (lh_inputs s) and m = LENGTH xs + LENGTH (CONS x tail) in
    lh_target s < LENGTH ls /\
    lh_walk_fields k w r p (lh_inputs s) zs (lh_row_values p zs)
    ==> lh_eval k w r (lh_row_values q zs)
          (lh_child_body (LENGTH ls) m (LENGTH xs) s
             (lh_at_pos (n + m + LENGTH ls) (lh_target s))) =
        lh_app k (lh_run_args k (EL (lh_target s) ls)
          (MAP (lh_eval k w r (lh_row_values p zs)) (lh_child_args s)))
          (lh_run_args k x zs)`;
  lh_check "LH_ANSWER_TARGET" LH_ANSWER_TARGET
    `!k:num->A->bool w r d ps ls xs x tail s zs us vs peers.
    let u = lh_row_values d ps in
    let p = lh_row_values u xs in
    let q = lh_row_values u (APPEND (APPEND ls xs) (CONS x tail)) in
    let m = LENGTH xs + LENGTH (CONS x tail) in
    lh_pcount vs = LENGTH ps /\ lh_width vs = LENGTH ls /\
    lh_walk_fields k w r p (lh_inputs s) zs (lh_row_values p zs)
    ==> lh_eval k w r (lh_row_values q zs)
          (lh_answer_body us vs peers m (LENGTH xs) s) =
        lh_app k (lh_run_args k
          (lh_run_args k (w (lh_global (EL (lh_target s) peers) (MAP (lh_leval r) us)) [])
             (APPEND ps ls))
          (MAP (lh_eval k w r (lh_row_values p zs)) (lh_child_args s)))
          (lh_run_args k x zs)`;
  lh_check "LH_ROW_ACTION" LH_ROW_ACTION
    `!k:num->A->bool w r d ls xs us vs peers j.
    let E = lh_eval k w r (lh_row_values d (APPEND ls xs)) and ss = lh_row_shapes vs j in
    LENGTH ls = lh_width vs /\ j < LENGTH (lh_rows vs) /\ LENGTH ss = LENGTH xs
    ==> E (lh_row_body us vs peers j) =
      lh_run_args k (lh_run_args k (EL (LENGTH vs + j) ls) xs)
        (MAP (\i. E (lh_recur_call us vs peers (LENGTH xs) i (EL i ss))) (lh_children ss))`;;
