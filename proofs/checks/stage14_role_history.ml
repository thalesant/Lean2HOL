(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_NUMBER_TABLE; LH_HAS_ARITHMETIC; LH_ROLE_UPDATE;
     LH_ARITHMETIC_PREFIX; LH_BEFORE_BUILTINS; LH_PUBLIC_BELOW;
     LH_PUBLIC_COUNTING; LH_TWO_MAKE_CASES; LH_MAKE_COUNTING;
     LH_MAKE_BOOLEANS; LH_ZERO_ISSUE; LH_ZERO_BLOCK_KEYS;
     LH_SITE_HEADER_VALUE; LH_BASE_CTOR_VALUE; LH_COUNTING_FUNCTION;
     LH_BASE_PAIR_VALUES; LH_NUMBER_AGREES; LH_NUMBER_EQUATIONS;
     LH_ASSIGN_NUMBERS; LH_ROLE_TRIPLE; LH_NAT_DESIGNATION;
     LH_BOOL_DESIGNATION; LH_DESIGNATE_OUT; LH_DESIGNATE_STABLE;
     LH_ROLE_EXCEPT; LH_KEEP_QUOT_USE; LH_DESIGNATE_QUOT;
     LH_DESIGNATION_USES; LH_DESIGNATION_ADVANCE; LH_OP_TRANSACTION;
     LH_OP_DEPENDENCY; LH_OFLIST_TRANSACTION; LH_OFLIST_PROGRAM;
     LH_LIST_NO_TEXT; LH_DESIGNATE_NUMBERS; LH_DESIGNATE_BOOLEANS;
     LH_OTHER_DESIGNATIONS; LH_ASSIGNED_ROLES; LH_KEEP_BOOLEANS;
     LH_ARITHMETIC_EMPTY; LH_ARITHMETIC_KEEP; LH_DESIGNATED_STEP;
     LH_UNCHANGED_STEP; LH_ROLE_ADVANCE; LH_ROLE_RUN;
     LH_ROLE_HISTORY_SOUND] in
  if List.length results <> 46 || List.length (List.sort_uniq compare results) <> 46
  then failwith "stage 14 role_history inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 role_history result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PUBLIC_BELOW" LH_PUBLIC_BELOW
    `!k:num->A->bool a f j xs y. oc_sizes k /\ lh_public_node k a f j xs /\ MEM y xs
    ==> TC (lh_mem k) y a`;
  lh_check "LH_PUBLIC_COUNTING" LH_PUBLIC_COUNTING
    `!k:num->A->bool f d z s.
    oc_sizes k /\ lh_public_node k z f 0 [] /\
    (!x. x IN d ==> lh_public_node k (s x) f 1 [x]) /\
    (!a. a IN d <=> a = z \/ ?x. x IN d /\ a = s x)
    ==> lh_counting d z s`;
  lh_check "LH_TWO_MAKE_CASES" LH_TWO_MAKE_CASES
    `!k:num->A->bool c b w d t z s.
    oc_sizes k /\
    lh_local_laws k 1 (lh_family k c [] 0 1) [] []
      (lh_ctor_meanings k w b (\j. lh_star k)
        (lh_fam c [] [] (lh_succ lh_zero) [lh_con z [] [] [];lh_con s [] d []]))
      (w (lh_global c []) []) t
    ==> let a = w (lh_global c []) [] in
        a IN lh_class k 1 /\
        (!x. x IN lh_el k a <=> x = lh_make k 1 a 0 [] \/
              ?ys u. lh_walk_fields k w b (\j. lh_star k) d ys u /\ x = lh_make k 1 a 1 ys) /\
        (!j ys. ALL (lh_valid k) ys ==> lh_public_node k (lh_make k 1 a j ys) c j ys)`;
  lh_check "LH_MAKE_COUNTING" LH_MAKE_COUNTING
    `!k:num->A->bool c b w t z s.
    let a = w (lh_global c []) [] in
    oc_sizes k /\
    lh_local_laws k 1 (lh_family k c [] 0 1) [] []
      (lh_ctor_meanings k w b (\j. lh_star k)
        (lh_fam c [] [] (lh_succ lh_zero)
          [lh_con z [] [] [];lh_con s [] [lh_assume (lh_const_tm c [])] []]))
      a t
    ==> a IN lh_class k 1 /\
        lh_counting (lh_el k a) (lh_make k 1 a 0 []) (\x. lh_make k 1 a 1 [x])`;
  lh_check "LH_MAKE_BOOLEANS" LH_MAKE_BOOLEANS
    `!k:num->A->bool c b w t z s.
    let a = w (lh_global c []) [] in
    oc_sizes k /\
    lh_local_laws k 1 (lh_family k c [] 0 1) [] []
      (lh_ctor_meanings k w b (\j. lh_star k)
        (lh_fam c [] [] (lh_succ lh_zero)
          [lh_con z [] [] [];lh_con s [] [] []]))
      a t
    ==> a IN lh_class k 1 /\
        lh_coords (lh_el k a) (\p. if p then lh_make k 1 a 1 [] else lh_make k 1 a 0 [])`;
  lh_check "LH_ZERO_ISSUE" LH_ZERO_ISSUE
    `!cap e a c t.
    lh_step_check lh_catalog cap e a /\ MEM (lh_sig c 0 t) (lh_contribution a)
    ==> MEM (lh_checked c []) (lh_contribution a)`;
  lh_check "LH_ZERO_BLOCK_KEYS" LH_ZERO_BLOCK_KEYS
    `!l cap fs nr f c.
    let e = lh_record_run [] l in
    lh_program lh_catalog cap [] l /\ MEM (lh_block 0 fs nr) e /\ MEM f fs /\ MEM c (lh_ctors f)
    ==> MEM (lh_sig (lh_name f) 0 (lh_header f)) e /\ MEM (lh_checked (lh_name f) []) e /\
        MEM (lh_checked (lh_cname c) []) e`;
  lh_check "LH_SITE_HEADER_VALUE" LH_SITE_HEADER_VALUE
    `!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js.
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js
    ==> v (lh_global (lh_name f) (list_of_seq b m)) = y (lh_global (lh_name f) (list_of_seq b m)) /\
        lh_leval b h = lh_leval b (lh_height f)`;
  lh_check "LH_BASE_CTOR_VALUE" LH_BASE_CTOR_VALUE
    `!k:num->A->bool y l limit a cs nr j c ds.
    let e = lh_record_run [] l and f = lh_fam a [] [] (lh_succ lh_zero) cs in
    let value = y (lh_global a []) [] and op = y (lh_global c []) [] in
    lh_program lh_catalog limit [] l /\ MEM (lh_block 0 [f] nr) e /\
    lh_ctor_data k y e /\ j < LENGTH cs /\ EL j cs = lh_con c [] ds []
    ==> (ds = [] ==> op = lh_make k 1 value j []) /\
        (ds = [lh_assume (lh_const_tm a [])] ==>
          !x. x IN lh_el k value ==> lh_app k op x = lh_make k 1 value j [x])`;
  lh_check "LH_COUNTING_FUNCTION" LH_COUNTING_FUNCTION
    `!d:A->bool z f g.
    lh_counting d z f /\ (!x. x IN d ==> g x = f x) ==> lh_counting d z g`;
  lh_check "LH_BASE_PAIR_VALUES" LH_BASE_PAIR_VALUES
    `!k:num->A->bool raw next cap l a z s ds nr.
    let handler = lh_block_handler k next in
    let w = lh_prefix_table k raw handler l in
    let cs = [lh_con z [] [] []; lh_con s [] ds []] in
    let value = w (lh_global a []) [] and zero = w (lh_global z []) []
    and succ = w (lh_global s []) [] in
    lh_realized_prefix k raw handler cap l /\
    MEM (lh_block 0 [lh_fam a [] [] (lh_succ lh_zero) cs] nr) (lh_record_run [] l)
    ==> (ds = [lh_assume (lh_const_tm a [])] ==>
           value IN lh_class k 1 /\ lh_counting (lh_el k value) zero (lh_app k succ)) /\
        (ds = [] ==>
           value IN lh_class k 1 /\ lh_coords (lh_el k value) (\p. if p then succ else zero))`;
  lh_check "LH_NUMBER_AGREES" LH_NUMBER_AGREES
    `!k:num->A->bool w e out. ~lh_present e lh_nat_roles
    ==> lh_agrees (lh_vocab e) w (lh_number_table k w out)`;
  lh_check "LH_NUMBER_EQUATIONS" LH_NUMBER_EQUATIONS
    `!k:num->A->bool w out.
    (!n. lh_number_table k w out (lh_number n) [] =
         ITER n (lh_app k (lh_val w out lh_r_s)) (lh_val w out lh_r_z)) /\
    (!e role. lh_val (lh_number_table k w out) e role = lh_val w e role)`;
  lh_check "LH_ASSIGN_NUMBERS" LH_ASSIGN_NUMBERS
    `!k:num->A->bool w out.
    lh_val w out lh_r_nat IN lh_class k 1 /\
    lh_counting (lh_el k (lh_val w out lh_r_nat)) (lh_val w out lh_r_z)
      (lh_app k (lh_val w out lh_r_s))
    ==> lh_numbers k (lh_number_table k w out) out
       (\n. ITER n (lh_app k (lh_val w out lh_r_s)) (lh_val w out lh_r_z))`;
  lh_check "LH_ROLE_TRIPLE" LH_ROLE_TRIPLE
    `!e out i j k a b c.
    out = APPEND e (MAP2 lh_roleof [i;j;k] [a;b;c]) /\
    (!op d. MEM op [i;j;k] ==> ~MEM (lh_roleof op d) e) /\
    ~(i = j) /\ ~(i = k) /\ ~(j = k)
    ==> ~lh_present e [i;j;k] /\ lh_present out [i;j;k] /\
        lh_id_of out i = a /\ lh_id_of out j = b /\ lh_id_of out k = c`;
  lh_check "LH_NAT_DESIGNATION" LH_NAT_DESIGNATION
    `!k:num->A->bool raw next cap l cs out.
    let handler = lh_block_handler k next in
    let w = lh_prefix_table k raw handler l and e = lh_record_run [] l in
    lh_realized_prefix k raw handler cap l /\ lh_designate e lh_nat_roles cs out
    ==> ~lh_present e lh_nat_roles /\ lh_present out lh_nat_roles /\
        lh_agrees (lh_vocab e) w (lh_number_table k w out) /\
        (?en. lh_numbers k (lh_number_table k w out) out en)`;
  lh_check "LH_BOOL_DESIGNATION" LH_BOOL_DESIGNATION
    `!k:num->A->bool raw next cap l cs out.
    let handler = lh_block_handler k next in
    let w = lh_prefix_table k raw handler l and e = lh_record_run [] l in
    lh_realized_prefix k raw handler cap l /\ lh_designate e lh_bool_roles cs out
    ==> ~lh_present e lh_bool_roles /\ lh_present out lh_bool_roles /\
        (?bt. lh_booleans k w out bt)`;
  lh_check "LH_DESIGNATE_OUT" LH_DESIGNATE_OUT
    `!cap e a ks cs.
    lh_step_check lh_catalog cap e a /\ FST a = lh_designation ks cs
    ==> lh_designate e ks cs (lh_record_out e a)`;
  lh_check "LH_DESIGNATE_STABLE" LH_DESIGNATE_STABLE
    `!e out ks cs. lh_designate e ks cs out
    ==> (!n fs nr. MEM (lh_block n fs nr) out ==> MEM (lh_block n fs nr) e) /\
        (!n h vs peers bodies. MEM (lh_group n h vs peers bodies) out ==> MEM (lh_group n h vs peers bodies) e) /\
        (!j. lh_export out j ==> lh_export e j) /\
        (!op. ~MEM op ks ==> (!c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e))`;
  lh_check "LH_ROLE_EXCEPT" LH_ROLE_EXCEPT
    `!e out ks.
    (!op. ~MEM op ks ==> (!c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e))
    ==> (!op. ~MEM op ks ==> lh_id_of out op = lh_id_of e op) /\
        (!ops. ALL (\op. ~MEM op ks) ops ==> (lh_present out ops <=> lh_present e ops))`;
  lh_check "LH_KEEP_QUOT_USE" LH_KEEP_QUOT_USE
    `!k:num->A->bool w e out m r cap.
    lh_bound_names e /\ lh_same_keys e out /\ ~MEM lh_templates out /\
    lh_qmajor out = lh_qmajor e /\
    lh_id_of out lh_r_mk = lh_id_of e lh_r_mk /\
    lh_id_of out lh_r_qind = lh_id_of e lh_r_qind /\
    lh_id_of out lh_r_qlift = lh_id_of e lh_r_qlift /\
    lh_q_domains k w e m r cap
    ==> lh_q_domains k w out m r cap`;
  lh_check "LH_DESIGNATE_QUOT" LH_DESIGNATE_QUOT
    `!k:num->A->bool w e out m r cap ks cs.
    lh_bound_names e /\ lh_same_keys e out /\ ~MEM lh_templates out /\
    lh_designate e ks cs out /\ lh_q_domains k w e m r cap
    ==> lh_q_domains k w out m r cap`;
  lh_check "LH_DESIGNATION_USES" LH_DESIGNATION_USES
    `!k:num->A->bool w e out v ks cs.
    lh_prepared e /\ lh_indexed e /\ lh_prepared out /\ lh_same_keys e out /\
    lh_vocab e SUBSET lh_vocab out /\ lh_agrees (lh_vocab e) w v /\
    lh_prior_uses k w e /\ lh_designate e ks cs out /\ lh_has_arithmetic k v out
    ==> lh_prior_uses k v out`;
  lh_check "LH_DESIGNATION_ADVANCE" LH_DESIGNATION_ADVANCE
    `!k:num->A->bool raw handler limit l a ks cs.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let out = lh_record_out e a and v = lh_advance k raw handler e w a in
    lh_realized_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_designation ks cs /\ lh_agrees (lh_vocab e) w v /\ lh_has_arithmetic k v out
    ==> lh_realized_prefix k raw handler limit (APPEND l [a])`;
  lh_check "LH_OP_TRANSACTION" LH_OP_TRANSACTION
    `!tx e r cap items op c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof op c) items /\ MEM op lh_ops
    ==> lh_present e lh_nat_roles /\ (lh_compare op ==> lh_present e lh_bool_roles)`;
  lh_check "LH_OP_DEPENDENCY" LH_OP_DEPENDENCY
    `!l cap op. let e = lh_record_run [] l in
    lh_program lh_catalog cap [] l /\ MEM op lh_ops /\ lh_present e [op]
    ==> lh_present e lh_nat_roles /\ (lh_compare op ==> lh_present e lh_bool_roles)`;
  lh_check "LH_OFLIST_TRANSACTION" LH_OFLIST_TRANSACTION
    `!tx e r cap items c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof lh_r_oflist c) items ==> lh_present e [lh_r_list;lh_r_nil;lh_r_cons]`;
  lh_check "LH_OFLIST_PROGRAM" LH_OFLIST_PROGRAM
    `!l cap e. lh_program lh_catalog cap e l /\
    (!c. MEM (lh_roleof lh_r_oflist c) e ==> lh_present e [lh_r_list;lh_r_nil;lh_r_cons])
    ==> !c. MEM (lh_roleof lh_r_oflist c) (lh_record_run e l)
            ==> lh_present (lh_record_run e l) [lh_r_list;lh_r_nil;lh_r_cons]`;
  lh_check "LH_LIST_NO_TEXT" LH_LIST_NO_TEXT
    `!l limit out cs.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_designate e [lh_r_list;lh_r_nil;lh_r_cons] cs out
    ==> ~lh_present out lh_text_roles`;
  lh_check "LH_DESIGNATE_NUMBERS" LH_DESIGNATE_NUMBERS
    `!k:num->A->bool w l limit out cs.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_designate e lh_nat_roles cs out /\
    lh_has_arithmetic k w e /\ ~lh_present e lh_nat_roles /\
    (?en. lh_numbers k (lh_number_table k w out) out en)
    ==> lh_has_arithmetic k (lh_number_table k w out) out`;
  lh_check "LH_DESIGNATE_BOOLEANS" LH_DESIGNATE_BOOLEANS
    `!k:num->A->bool w l limit out cs.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_designate e lh_bool_roles cs out /\
    lh_has_arithmetic k w e /\ ~lh_present e lh_bool_roles /\
    (?bt. lh_booleans k w out bt)
    ==> lh_has_arithmetic k w out`;
  lh_check "LH_OTHER_DESIGNATIONS" LH_OTHER_DESIGNATIONS
    `!k:num->A->bool w l limit out ks cs.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_designate e ks cs out /\
    lh_has_arithmetic k w e /\ ~(ks = lh_nat_roles) /\ ~(ks = lh_bool_roles)
    ==> lh_has_arithmetic k w out`;
  lh_check "LH_ASSIGNED_ROLES" LH_ASSIGNED_ROLES
    `!k:num->A->bool raw next limit l a ks cs.
    let handler = lh_block_handler k next in
    let w = lh_prefix_table k raw handler l and e = lh_record_run [] l in
    let out = lh_record_out e a and v = lh_role_update k e w a in
    lh_realized_prefix k raw handler limit l /\ lh_has_arithmetic k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_designation ks cs
    ==> lh_agrees (lh_vocab e) w v /\ lh_has_arithmetic k v out`;
  lh_check "LH_KEEP_BOOLEANS" LH_KEEP_BOOLEANS
    `!k:num->A->bool w v e out.
    lh_has_arithmetic k w e /\ lh_prior_uses k v out /\ lh_agrees (lh_vocab e) w v /\
    (!op c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e)
    ==> lh_has_arithmetic k v out`;
  lh_check "LH_ARITHMETIC_EMPTY" LH_ARITHMETIC_EMPTY
    `!k:num->A->bool raw handler limit.
    oc_sizes k ==> lh_arithmetic_prefix k raw handler limit []`;
  lh_check "LH_ARITHMETIC_KEEP" LH_ARITHMETIC_KEEP
    `!k:num->A->bool raw handler limit l a.
    let e = lh_record_run [] l in
    lh_arithmetic_prefix k raw handler limit l /\
    lh_realized_prefix k raw handler limit (APPEND l [a]) /\
    (!op c. MEM (lh_roleof op c) (lh_record_out e a) <=> MEM (lh_roleof op c) e)
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [a])`;
  lh_check "LH_DESIGNATED_STEP" LH_DESIGNATED_STEP
    `!k:num->A->bool raw next limit l a ks cs.
    let handler = lh_block_handler k next in
    let w = lh_prefix_table k raw handler l and e = lh_record_run [] l in
    lh_arithmetic_prefix k raw handler limit l /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_designation ks cs /\
    next e w a = lh_role_update k e w a
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [a])`;
  lh_check "LH_UNCHANGED_STEP" LH_UNCHANGED_STEP
    `!k:num->A->bool raw next limit l a.
    let handler = lh_block_handler k next in
    let w = lh_prefix_table k raw handler l and e = lh_record_run [] l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\
    (lh_plain_record a \/ (lh_inductive_record a /\ lh_agrees (lh_vocab e) w (next e w a)))
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [a])`;
  lh_check "LH_ROLE_ADVANCE" LH_ROLE_ADVANCE
    `!k:num->A->bool raw limit l a.
    let handler = lh_block_handler k (lh_role_update k) in
    let w = lh_prefix_table k raw handler l and e = lh_record_run [] l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\ lh_before_builtins a
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [a])`;
  lh_check "LH_ROLE_RUN" LH_ROLE_RUN
    `!l k:num->A->bool raw limit xs.
    let handler = lh_block_handler k (lh_role_update k) in
    let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
    lh_arithmetic_prefix k raw handler limit xs /\ lh_program lh_catalog limit e l /\
    lh_ax k raw handler e w l /\ ALL lh_before_builtins l
    ==> lh_arithmetic_prefix k raw handler limit (APPEND xs l)`;
  lh_check "LH_ROLE_HISTORY_SOUND" LH_ROLE_HISTORY_SOUND
    `!k:num->A->bool raw limit l.
    let handler = lh_block_handler k (lh_role_update k) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ax k raw handler [] (lh_initial k) l /\
    ALL lh_before_builtins l
    ==> lh_arithmetic_prefix k raw handler limit l /\ lh_live k e w /\
        lh_predicate_complete k w e /\
        (!m r cap g x y t. lh_derives e m r cap (lh_eq g x y t) ==> lh_holds k w r g x y t) /\
        (!xs ys. l = APPEND xs ys ==>
          lh_arithmetic_prefix k raw handler limit xs /\
          lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs) w)`;;
