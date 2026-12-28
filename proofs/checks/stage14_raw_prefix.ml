(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_POST_KEY; LH_RAW_AGREEMENT; LH_CHOOSE_RAW;
     LH_OFFER_TEST; LH_PICK_POSTULATE; LH_CHOSEN_RAW;
     LH_TEST_SUBSET; LH_RAW_AT_STEP; LH_RAW_AGREE_CONS;
     LH_RAW_PREFIX; LH_POST_SIGNATURE; LH_POST_FRESH;
     LH_POST_DISJOINT; LH_CHOICE_HEAD; LH_CHOICE_TAIL;
     LH_CHOICE_AX; LH_CHOICE_PREFIX; LH_CHOICE_TABLE;
     LH_CHOICE_DEFAULT; LH_CHOICE_AT; LH_AX_BY_PREFIX;
     LH_CHOSEN_AT; LH_TEST_SPLIT; LH_CHOSEN_TEST;
     LH_SELECTIVE_AX] in
  if List.length results <> 25 || List.length (List.sort_uniq compare results) <> 25
  then failwith "stage 14 raw_prefix inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 raw_prefix result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_RAW_AT_STEP" LH_RAW_AT_STEP
    `!k:num->A->bool raw alt handler e w a.
    (!z. lh_post_key a z ==> raw z = alt z)
    ==> lh_advance k raw handler e w a = lh_advance k alt handler e w a /\
        (lh_raw_test k w raw (lh_contribution a) (FST a) <=>
         lh_raw_test k w alt (lh_contribution a) (FST a))`;
  lh_check "LH_RAW_AGREE_CONS" LH_RAW_AGREE_CONS
    `!a l raw:lh_symbol->A alt.
    lh_raw_agreement (CONS a l) raw alt <=>
    (!z. lh_post_key a z ==> raw z = alt z) /\ lh_raw_agreement l raw alt`;
  lh_check "LH_RAW_PREFIX" LH_RAW_PREFIX
    `!l k:num->A->bool raw alt handler e w.
    lh_raw_agreement l raw alt ==>
    lh_build k raw handler e w l = lh_build k alt handler e w l /\
    (lh_ax k raw handler e w l <=> lh_ax k alt handler e w l)`;
  lh_check "LH_POST_SIGNATURE" LH_POST_SIGNATURE
    `!catalog cap e a c ns. lh_step_check catalog cap e a /\ lh_post_key a (lh_global c ns)
    ==> (?n t. MEM (lh_sig c n t) (lh_record_out e a)) /\
        (!n t. ~MEM (lh_sig c n t) e)`;
  lh_check "LH_POST_FRESH" LH_POST_FRESH
    `!l catalog cap e c ns. lh_program catalog cap e l /\
    (?a. MEM a l /\ lh_post_key a (lh_global c ns))
    ==> !n t. ~MEM (lh_sig c n t) e`;
  lh_check "LH_POST_DISJOINT" LH_POST_DISJOINT
    `!catalog cap e a l. lh_program catalog cap e (CONS a l)
    ==> !b z. MEM b l /\ lh_post_key b z ==> ~lh_post_key a z`;
  lh_check "LH_CHOICE_HEAD" LH_CHOICE_HEAD
    `!k:num->A->bool handler pick base e w a l.
     let raw = lh_choose_raw k handler pick base e w (CONS a l) in
     lh_advance k raw handler e w a = lh_advance k (pick e w a) handler e w a /\
     (lh_raw_test k w raw (lh_contribution a) (FST a) <=>
      lh_raw_test k w (pick e w a) (lh_contribution a) (FST a))`;
  lh_check "LH_CHOICE_TAIL" LH_CHOICE_TAIL
    `!catalog cap e a l k:num->A->bool handler pick base w.
    lh_program catalog cap e (CONS a l) ==>
    lh_raw_agreement l (lh_choose_raw k handler pick base e w (CONS a l))
       (lh_choose_raw k handler pick base (lh_record_out e a)
          (lh_advance k (pick e w a) handler e w a) l)`;
  lh_check "LH_CHOICE_AX" LH_CHOICE_AX
    `!l catalog cap e k:num->A->bool handler pick base w.
    lh_program catalog cap e l ==>
    (lh_ax k (lh_choose_raw k handler pick base e w l) handler e w l <=>
     lh_offer_test k handler pick e w l)`;
  lh_check "LH_CHOICE_PREFIX" LH_CHOICE_PREFIX
    `!xs ys k:num->A->bool handler pick base e w.
    lh_raw_agreement xs (lh_choose_raw k handler pick base e w (APPEND xs ys))
                        (lh_choose_raw k handler pick base e w xs)`;
  lh_check "LH_CHOICE_TABLE" LH_CHOICE_TABLE
    `!xs ys k:num->A->bool handler pick base.
    lh_prefix_table k (lh_choose_raw k handler pick base [] (lh_initial k) (APPEND xs ys))
      handler xs =
    lh_prefix_table k (lh_choose_raw k handler pick base [] (lh_initial k) xs)
      handler xs`;
  lh_check "LH_CHOICE_DEFAULT" LH_CHOICE_DEFAULT
    `!l k:num->A->bool handler pick base e w z.
    (!a. MEM a l ==> ~lh_post_key a z)
    ==> lh_choose_raw k handler pick base e w l z = base z`;
  lh_check "LH_CHOICE_AT" LH_CHOICE_AT
    `!xs ys a catalog cap e k:num->A->bool handler pick base w z.
    let raw = lh_choose_raw k handler pick base e w (APPEND xs (CONS a ys)) in
    lh_program catalog cap e (APPEND xs (CONS a ys)) /\ lh_post_key a z
    ==> raw z = pick (lh_record_run e xs) (lh_build k raw handler e w xs) a z`;
  lh_check "LH_AX_BY_PREFIX" LH_AX_BY_PREFIX
    `!l k:num->A->bool raw handler e w.
    (!xs a ys. l = APPEND xs (CONS a ys) /\ lh_ax k raw handler e w xs
       ==> lh_raw_test k (lh_build k raw handler e w xs) raw (lh_contribution a) (FST a))
    ==> lh_ax k raw handler e w l`;
  lh_check "LH_CHOSEN_AT" LH_CHOSEN_AT
    `!k:num->A->bool handler sel provide base catalog cap l xs a ys z.
    let raw = lh_chosen_raw k handler sel provide base l in
    let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
    lh_program catalog cap [] l /\ l = APPEND xs (CONS a ys) /\ lh_post_key a z
    ==> raw z = if sel e a z then provide e w a z else base z`;
  lh_check "LH_TEST_SPLIT" LH_TEST_SPLIT
    `!k:num->A->bool raw sel provide base w (e:lh_item list) a.
    (!z. lh_post_key a z ==> raw z = if sel e a z then provide e w a z else base z)
    ==> (lh_raw_test k w raw (lh_contribution a) (FST a) <=>
         lh_test_subset k sel (provide e w a) w e a /\
         lh_test_subset k (\e a z. ~sel e a z) base w e a)`;
  lh_check "LH_CHOSEN_TEST" LH_CHOSEN_TEST
    `!k:num->A->bool handler sel provide base catalog cap l xs a ys.
    let raw = lh_chosen_raw k handler sel provide base l in
    let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
    lh_program catalog cap [] l /\ l = APPEND xs (CONS a ys)
    ==> (lh_raw_test k w raw (lh_contribution a) (FST a) <=>
         lh_test_subset k sel (provide e w a) w e a /\
         lh_test_subset k (\e a z. ~sel e a z) base w e a)`;
  lh_check "LH_SELECTIVE_AX" LH_SELECTIVE_AX
    `!k:num->A->bool handler sel provide base catalog cap l.
    let raw = lh_chosen_raw k handler sel provide base l in
    lh_program catalog cap [] l /\
    (!xs a ys. let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
        l = APPEND xs (CONS a ys) /\ lh_ax k raw handler [] (lh_initial k) xs
        ==> lh_test_subset k sel (provide e w a) w e a)
    ==> (lh_ax k raw handler [] (lh_initial k) l <=>
         !xs a ys. let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
           l = APPEND xs (CONS a ys) ==> lh_test_subset k (\e a z. ~sel e a z) base w e a)`;;
