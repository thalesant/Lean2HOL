(* Audit all results and compare every lemma with its expected conclusion. *)
let () =
  let results =
    [LH_TWO_SLICES; LH_SPLIT_VECTOR; LH_PAINT_DUPLICATE;
     LH_DUPLICATE_PLUG; LH_DUPLICATE_TEST; LH_POSITION_TEST;
     LH_PAINT_FEED; LH_PAINT_CLOSED; LH_PAINT_OPEN;
     LH_PAINT_APPEND; LH_PAINT_LIST_VALUE; LH_PAINT_ROW;
     LH_PAINT_READ; LH_PAINT_EL; LH_PAINT_PROJECT;
     LH_PAINT_LET] in
  if List.length results <> 16 || List.length (List.sort_uniq compare results) <> 16
  then failwith "Stage 14 positions inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 positions result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_TWO_SLICES" LH_TWO_SLICES
    `!P:lh_term->A lh_note->bool x y.
    lh_slice (lh_vector_notes P [x;y]) 0 = P x /\
    lh_slice (lh_vector_notes P [x;y]) (SUC 0) = P y`;
  lh_check "LH_SPLIT_VECTOR" LH_SPLIT_VECTOR
    `!P:lh_term->A lh_note->bool x y.
    ~(P x = P y) ==> ~(?Q. lh_vector_notes Q [x;x] = lh_vector_notes P [x;y])`;
  lh_check "LH_PAINT_DUPLICATE" LH_PAINT_DUPLICATE
    `!k:num->A->bool w r N J G d h i t g tag.
    let x = lh_apply (lh_var i) t and y = lh_const_tm g [] in
    let P = lh_notes k w r N J G d h and E = lh_eval k w r d in
    h i = {} /\ G (lh_global g []) = {lh_stop tag []} /\ ~N (w (lh_global g []) []) /\
    E x = w (lh_global g []) []
    ==> ALL2 (lh_painted (\a. a = x) g 0) [x;x] [x;y] /\
        MAP E [x;x] = MAP E [x;y] /\
        ~(?Q. lh_vector_notes Q [x;x] = lh_vector_notes P [x;y])`;
  lh_check "LH_DUPLICATE_PLUG" LH_DUPLICATE_PLUG
    `!g c.
    let x = lh_apply (lh_var 0) (lh_var 1) and y = lh_const_tm g [] in
    let body = \z. lh_call c [] [lh_apply (lh_var 0) (lh_var 2); z] in
    let raw = body (lh_weaken 1 x) and marked = body y in
    lh_painted (\a. a = x) g 1 raw marked /\
    lh_plug (lh_var 0) raw = lh_call c [] [x;x] /\
    lh_plug (lh_var 0) marked = lh_call c [] [x;y]`;
  lh_check "LH_DUPLICATE_TEST" LH_DUPLICATE_TEST
    `!k:num->A->bool a b g.
    let x = lh_apply (lh_var 0) (lh_var 1) and y = lh_const_tm g [] in
    let w = \z (xs:A list). lh_app k a b and d = lh_push a (\i. b) in
    let G = \z. {lh_stop 0 ([]:A list)} in
    let P = lh_notes k w I (\z. F) I G d (\i. {}) and E = lh_eval k w I d in
    ALL2 (lh_painted (\p. p = x) g 0) [x;x] [x;y] /\ MAP E [x;x] = MAP E [x;y] /\
    ~(?Q. lh_vector_notes Q [x;x] = lh_vector_notes P [x;y])`;
  lh_check "LH_POSITION_TEST" LH_POSITION_TEST
    `!k:num->A->bool w r N J G d h j a P x y.
    let z = lh_build_notes j [a;a] (lh_vector_notes P [x;y]) in
    lh_read_notes j z (lh_row_notes k w r N J G d h (lh_var 0)) = P y /\
    lh_read_notes j z (lh_row_notes k w r N J G d h (lh_var 1)) = P x`;
  lh_check "LH_PAINT_FEED" LH_PAINT_FEED
    `!xs ys P g n s t.
    ALL2 (lh_painted P g n) xs ys /\ (!i. lh_painted P g n (s i) (t i))
    ==> LENGTH xs = LENGTH ys /\
        (!i. lh_painted P g n (lh_feed s xs i) (lh_feed t ys i))`;
  lh_check "LH_PAINT_CLOSED" LH_PAINT_CLOSED
    `!xs t s. lh_scope (LENGTH xs) t ==> lh_sub (lh_feed s xs) t = lh_open_many xs t`;
  lh_check "LH_PAINT_OPEN" LH_PAINT_OPEN
    `!xs ys P g n t.
    ALL2 (lh_painted P g n) xs ys /\ lh_scope (LENGTH xs) t
    ==> lh_painted P g n (lh_open_many xs t) (lh_open_many ys t)`;
  lh_check "LH_PAINT_APPEND" LH_PAINT_APPEND
    `!xs ys zs ws P g n.
    ALL2 (lh_painted P g n) xs ys /\ ALL2 (lh_painted P g n) zs ws
    ==> ALL2 (lh_painted P g n) (APPEND xs zs) (APPEND ys ws)`;
  lh_check "LH_PAINT_LIST_VALUE" LH_PAINT_LIST_VALUE
    `!xs ys k:num->A->bool w r d base P g n.
    ALL2 (lh_painted P g n) xs ys /\ lh_shifted base n d /\
    (!p. P p ==> lh_eval k w r base p = w (lh_global g []) [])
    ==> MAP (lh_eval k w r d) xs = MAP (lh_eval k w r d) ys`;
  lh_check "LH_PAINT_ROW" LH_PAINT_ROW
    `!k:num->A->bool w r N J G d h base P g n args args' xs xs' t.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_scope (LENGTH (APPEND args xs)) t /\
    ALL2 (lh_painted P g n) args args' /\ ALL2 (lh_painted P g n) xs xs'
    ==> lh_painted P g n (lh_open_many (APPEND args xs) t)
                         (lh_open_many (APPEND args' xs') t) /\
        lh_row_notes k w r N J G (lh_row_values (E o lh_feed lh_var args))
          (R o lh_feed lh_var args') t (MAP E xs) (lh_vector_notes R xs') =
        R (lh_open_many (APPEND args' xs') t)`;
  lh_check "LH_PAINT_READ" LH_PAINT_READ
    `!k:num->A->bool w r N J G d h base P g n args args' xs xs' t j.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_scope (LENGTH (APPEND args xs)) t /\
    ALL2 (lh_painted P g n) args args' /\ ALL2 (lh_painted P g n) xs xs'
    ==> lh_painted P g n (lh_open_many (APPEND args xs) t)
                         (lh_open_many (APPEND args' xs') t) /\
        lh_read_notes j (lh_build_notes j (MAP E xs) (lh_vector_notes R xs'))
          (lh_row_notes k w r N J G (lh_row_values (E o lh_feed lh_var args))
            (R o lh_feed lh_var args') t) =
        R (lh_open_many (APPEND args' xs') t)`;
  lh_check "LH_PAINT_EL" LH_PAINT_EL
    `!xs ys P g n i.
    ALL2 (lh_painted P g n) xs ys /\ i < LENGTH xs
    ==> i < LENGTH ys /\ lh_painted P g n (EL i xs) (EL i ys)`;
  lh_check "LH_PAINT_PROJECT" LH_PAINT_PROJECT
    `!k:num->A->bool w r N J G d h base P g n f i z z' xs ys.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    (!j. lh_admissible N (d j) (h j)) /\
    lh_painted P g n z z' /\ ALL2 (lh_painted P g n) xs ys /\ i < LENGTH xs /\
    E (lh_proj_tm f i z) = E (EL i xs) /\
    R z' = lh_build_notes (J f) (MAP E xs) (lh_vector_notes R ys)
    ==> lh_painted P g n (EL i xs) (EL i ys) /\ R (lh_proj_tm f i z') = R (EL i ys)`;
  lh_check "LH_PAINT_LET" LH_PAINT_LET
    `!k:num->A->bool w r N J G d h P g n a x b x' b'.
    lh_painted P g n x x' /\ lh_painted P g (SUC n) b b'
    ==> lh_painted P g n (lh_plug x b) (lh_plug x' b') /\
        lh_notes k w r N J G d h (lh_let a x' b') = lh_notes k w r N J G d h (lh_plug x' b')`;;
