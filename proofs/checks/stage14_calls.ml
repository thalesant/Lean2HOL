(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_ASKS; LH_INPUT_FLOW; LH_SLOT_VECTOR;
     LH_SLOT_BUILD; LH_SLOT_PEER; LH_TWO_STEP;
     LH_TWO_BANK; LH_CURRY_ASK; LH_STACK_CONS;
     LH_CURRY_ASKS; LH_SLOT_SLICE; LH_SLOT_MAP;
     LH_SLOT_BUILD_FLOW; LH_SLOT_BUILD_CLEAN; LH_SLOT_LENGTH;
     LH_SLOT_APPEND; LH_SLOT_BUILD_CALL; LH_SLOT_PEER_BODY;
     LH_SLOT_PEER_FLOW; LH_READ_TAG; LH_SLOT_PEER_SELECT;
     LH_SLOT_PEER_CALL; LH_TWO_BANK_LAWS; LH_TWO_ENTRIES;
     LH_TWO_BUILD_CALL; LH_TWO_PEER_CALL; LH_TWO_INSTALLED_CALL;
     LH_TWO_MARKED_CALL; LH_TWO_INDEPENDENT_CALL] in
  if List.length results <> 29 || List.length (List.sort_uniq compare results) <> 29
  then failwith "stage 14 calls inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 calls result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_CURRY_ASK" LH_CURRY_ASK
    `!N:A->bool b xs p n x u.
    lh_input_flow b /\ lh_admissible N x u ==>
    lh_ask (lh_curry_notes N b xs p (SUC n)) x u =
    lh_curry_notes N b (CONS x xs) (lh_push u p) n`;
  lh_check "LH_STACK_CONS" LH_STACK_CONS
    `!xs:A list u p. lh_row_values p (CONS u xs) = lh_row_values (lh_push u p) xs`;
  lh_check "LH_CURRY_ASKS" LH_CURRY_ASKS
    `!xs:A list us N b ys p. lh_input_flow b /\ ALL2 (lh_admissible N) xs us ==>
    lh_asks xs us (lh_curry_notes N b ys p (LENGTH xs)) =
    b (APPEND (REVERSE xs) ys) (lh_row_values p us)`;
  lh_check "LH_SLOT_SLICE" LH_SLOT_SLICE
    `!us:(A lh_note->bool)list i. i < LENGTH us ==>
    lh_slice (lh_slot_vector us) i = EL i us`;
  lh_check "LH_SLOT_MAP" LH_SLOT_MAP
    `!xs R:lh_term->A lh_note->bool.
    lh_slot_vector (MAP R xs) = lh_vector_notes R xs`;
  lh_check "LH_SLOT_BUILD_FLOW" LH_SLOT_BUILD_FLOW
    `!j m xs:A list p:(X->bool)->num->A lh_note->bool.
    (!i. lh_flow (\s. p s i)) ==> lh_flow (\s. lh_slot_build j m xs (p s))`;
  lh_check "LH_SLOT_BUILD_CLEAN" LH_SLOT_BUILD_CLEAN
    `!j m xs:A list p. (!i. lh_pure (p i)) ==> lh_pure (lh_slot_build j m xs p)`;
  lh_check "LH_SLOT_LENGTH" LH_SLOT_LENGTH
    `!xs:A list us N. ALL2 (lh_admissible N) xs us ==> LENGTH xs = LENGTH us`;
  lh_check "LH_SLOT_APPEND" LH_SLOT_APPEND
    `!ps:A list us xs vs N.
    ALL2 (lh_admissible N) ps us /\ ALL2 (lh_admissible N) xs vs ==>
    ALL2 (lh_admissible N) (APPEND ps xs) (APPEND us vs)`;
  lh_check "LH_SLOT_BUILD_CALL" LH_SLOT_BUILD_CALL
    `!N:A->bool j ps xs us vs.
    ALL2 (lh_admissible N) ps us /\ ALL2 (lh_admissible N) xs vs ==>
    lh_asks (APPEND ps xs) (APPEND us vs)
      (lh_curry_notes N (lh_slot_build j (LENGTH ps)) [] (\i. {}) (LENGTH (APPEND ps xs))) =
    lh_build_notes j xs (lh_slot_vector vs)`;
  lh_check "LH_SLOT_PEER_BODY" LH_SLOT_PEER_BODY
    `!k:num->A->bool w r N J d h tags row G xs p.
    lh_slot_peer k w r N J d h tags row G xs p =
    {t | ?j. tags j /\ t IN lh_stack_read k w r N J G h j (row j)
                             (lh_row_values d (REVERSE xs)) p}`;
  lh_check "LH_SLOT_PEER_FLOW" LH_SLOT_PEER_FLOW
    `!k:num->A->bool w r N J d h tags row G.
    lh_input_flow (lh_slot_peer k w r N J d h tags row G)`;
  lh_check "LH_READ_TAG" LH_READ_TAG
    `!i j xs:A list s b t.
    t IN lh_read_notes i (lh_build_notes j xs s) b ==> i = j`;
  lh_check "LH_SLOT_PEER_SELECT" LH_SLOT_PEER_SELECT
    `!k:num->A->bool w r N J d h tags row G xs p j ys s.
    tags j /\ p 0 = lh_build_notes j ys s ==>
    lh_slot_peer k w r N J d h tags row G xs p =
    lh_stack_read k w r N J G h j (row j) (lh_row_values d (REVERSE xs)) p`;
  lh_check "LH_SLOT_PEER_CALL" LH_SLOT_PEER_CALL
    `!k:num->A->bool w r N J d tags row G args us ix vs z j xs s.
    let major = lh_build_notes j xs s in
    let values = APPEND args (APPEND ix [z])
    and records = APPEND us (APPEND vs [major]) in
    tags j /\ ALL2 (lh_admissible N) args us /\ ALL2 (lh_admissible N) ix vs /\
    lh_admissible N z major ==>
    lh_asks values records
      (lh_curry_notes N (lh_slot_peer k w r N J d (LENGTH ix) tags row G)
                      [] (\i. {}) (LENGTH values)) =
    lh_row_notes k w r N J G (lh_row_values (lh_row_values d args))
      (lh_row_values (\i. {}) us) (row j) xs s`;
  lh_check "LH_TWO_BANK_LAWS" LH_TWO_BANK_LAWS
    `!k:num->A->bool w r N J d.
    let G = lh_two_bank k w r N J d in
    G = lh_two_step k w r N J d G /\ (!z. lh_pure (G z))`;
  lh_check "LH_TWO_ENTRIES" LH_TWO_ENTRIES
    `!k:num->A->bool w r N J d.
    let G = lh_two_bank k w r N J d in
    G (lh_global 1 []) = lh_curry_notes N (lh_slot_build 1 0) [] (\i. {}) 2 /\
    G (lh_global 2 []) = lh_curry_notes N
        (lh_slot_peer k w r N J d 2 (\j. j = 1)
           (\j. lh_row_body [] lh_two_views [2] 0) G) [] (\i. {}) 5`;
  lh_check "LH_TWO_BUILD_CALL" LH_TWO_BUILD_CALL
    `!k:num->A->bool w r J d a b s t.
    let G = lh_two_bank k w r (\x. F) J d in
    lh_asks [a;b] [s;t] (G (lh_global 1 [])) =
      lh_build_notes 1 [a;b] (lh_slot_vector [s;t])`;
  lh_check "LH_TWO_PEER_CALL" LH_TWO_PEER_CALL
    `!k:num->A->bool w r J d m f u v a b x y z s t.
    let G = lh_two_bank k w r (\x. F) J d in
    lh_asks [m;f;a;b;z] [u;v;x;y;lh_asks [a;b] [s;t] (G (lh_global 1 []))]
      (G (lh_global 2 [])) =
    lh_ask (lh_ask v a s) b t`;
  lh_check "LH_TWO_INSTALLED_CALL" LH_TWO_INSTALLED_CALL
    `!k:num->A->bool w r J d h m x y.
    let e = lh_permit r lh_two_out and E = lh_eval k w r d in
    let G = lh_two_bank k w r (\a. F) J d in
    let R = lh_notes k w r (\a. F) J G d h in
    lh_admitted lh_catalog r 3 [(lh_two_tx,[])] e /\
    MEM (lh_group 0 (lh_succ lh_zero) lh_two_views [2]
           [lh_row_body [] lh_two_views [2] 0]) e /\
    MEM (lh_checked 2 []) e /\ (!z. lh_pure (G z)) /\
    (E x IN lh_el k (lh_sort k 0) /\ E y IN lh_el k (lh_sort k 0) ==>
     R (lh_call 2 [] [m;lh_two_method;x;y;lh_call 1 [] [x;y]]) = R y)`;
  lh_check "LH_TWO_MARKED_CALL" LH_TWO_MARKED_CALL
    `!k:num->A->bool w r J m.
    let d = \i:num. lh_top k
    and h = lh_push {lh_stop 7 ([]:A list)} (\i. {}) in
    let G = lh_two_bank k w r (\a. F) J d in
    let R = lh_notes k w r (\a. F) J G d h in
    oc_sizes k ==>
    R (lh_var 1) = {} /\
    R (lh_call 2 [] [m;lh_two_method;lh_var 1;lh_var 0;
                        lh_call 1 [] [lh_var 1;lh_var 0]]) = {lh_stop 7 []}`;
  lh_check "LH_TWO_INDEPENDENT_CALL" LH_TWO_INDEPENDENT_CALL
    `!k:num->A->bool w r J d h m z.
    let G = lh_two_bank k w r (\a. F) J d in
    let a = lh_top k and E = lh_eval k w r d
    and R = lh_notes k w r (\a. F) J G d h in
    oc_sizes k ==>
    lh_asks [E m;E lh_two_method;a;a;z]
      [R m;R lh_two_method;{};{};
       lh_asks [a;a] [{};{lh_stop 7 []}] (G (lh_global 1 []))]
      (G (lh_global 2 [])) = {lh_stop 7 []}`;;
