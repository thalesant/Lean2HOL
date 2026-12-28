(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_ARITHMETIC_CHOICE; LH_PRIMITIVE_UPDATE; LH_ARITHMETIC_RECORD;
     LH_BUILTIN_PAGES; LH_BUILTIN_SHAPE; LH_BUILTIN_ADVANCE;
     LH_UNCHANGED_QUOTIENT; LH_ARITHMETIC_SCHEME; LH_ARITHMETIC_INSTALL;
     LH_ARITHMETIC_CHOSEN; LH_ARITHMETIC_AGREE; LH_ARITHMETIC_VALUE;
     LH_EXTENDED_ARITHMETIC; LH_HISTORY_ARITHMETIC; LH_PRIMITIVE_AT;
     LH_PRIMITIVE_BLOCK; LH_PRIMITIVE_ROLES; LH_ARITHMETIC_ADVANCE;
     LH_ACCEPTED_RUN; LH_ACCEPTED_RESULT; LH_ARITHMETIC_HISTORY_SOUND] in
  if List.length results <> 21 || List.length (List.sort_uniq compare results) <> 21
  then failwith "stage 14 arithmetic_history inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 arithmetic_history result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_BUILTIN_PAGES" LH_BUILTIN_PAGES
    `!limit e t op c n a b.
    let out = lh_record_out e t in
    lh_step_check lh_catalog limit e t /\ FST t = lh_builtin op c n a b
    ==> lh_fresh e [c] /\ lh_prim_scheme e op n a /\ (!i. ~MEM (lh_roleof op i) e) /\
        (b = lh_postulate \/ ?u. b = lh_open_def u /\ MEM op lh_ops /\ lh_catalog e op c u) /\
        ?ss. !x. MEM x out <=> x = lh_roleof op c \/ MEM x (APPEND e (lh_pages c n a b ss))`;
  lh_check "LH_BUILTIN_SHAPE" LH_BUILTIN_SHAPE
    `!limit e t op c n a b.
    let out = lh_record_out e t in
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b
    ==> lh_prepared out /\ lh_indexed out /\ lh_same_keys e out /\ lh_vocab e SUBSET lh_vocab out /\
        (!ns. ~(lh_global c ns IN lh_vocab e)) /\
        (lh_id_of out op = c) /\ lh_present out [op] /\
        (!p. ~(p = op) ==> (!i. MEM (lh_roleof p i) out <=> MEM (lh_roleof p i) e)) /\
        (!m fs nr. MEM (lh_block m fs nr) out ==> MEM (lh_block m fs nr) e) /\
        (!m l vs ps rs. MEM (lh_group m l vs ps rs) out ==> MEM (lh_group m l vs ps rs) e) /\
        (!j. lh_export out j /\ ~lh_export e j ==>
          ?s. lh_backs e t s /\
              (j = lh_value_req c (list_of_seq s n) a \/
               ?u. b = lh_open_def u /\ j = lh_delta_req c (list_of_seq s n) a u))`;
  lh_check "LH_BUILTIN_ADVANCE" LH_BUILTIN_ADVANCE
    `!k:num->A->bool raw handler limit l t op c n a b.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let out = lh_record_out e t and v = lh_advance k raw handler e w t in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ lh_agrees (lh_vocab e) w v /\ lh_has_arithmetic k v out /\
    (!u m r cap. lh_agrees (lh_vocab out) v u ==> lh_q_domains k u out m r cap) /\
    (!s d. lh_backs e t s ==>
      let ns = list_of_seq s n in
      v (lh_global c ns) [] IN lh_el k (lh_eval k v (lh_from_list ns) d a) /\
      (!x. b = lh_open_def x ==> v (lh_global c ns) [] = lh_eval k v (lh_from_list ns) d x))
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`;
  lh_check "LH_UNCHANGED_QUOTIENT" LH_UNCHANGED_QUOTIENT
    `!k:num->A->bool w e v out op.
    lh_prepared e /\ lh_prepared out /\ lh_same_keys e out /\ lh_vocab e SUBSET lh_vocab out /\
    lh_agrees (lh_vocab e) w v /\ lh_prior_uses k w e /\
    (!p. ~(p = op) ==> !i. MEM (lh_roleof p i) out <=> MEM (lh_roleof p i) e) /\
    ~MEM op [lh_r_quot;lh_r_mk;lh_r_qind;lh_r_qlift]
    ==> !u m r cap. lh_agrees (lh_vocab out) v u ==> lh_q_domains k u out m r cap`;
  lh_check "LH_ARITHMETIC_SCHEME" LH_ARITHMETIC_SCHEME
    `!e op n a. lh_prim_scheme e op n a /\ MEM op lh_ops
    ==> n = 0 /\ lh_present e lh_nat_roles /\
        (lh_compare op ==> lh_present e lh_bool_roles) /\
        a = lh_arr_tm (lh_sym e lh_r_nat) (lh_arr_tm (lh_sym e lh_r_nat)
               (lh_sym e (if lh_compare op then lh_r_bool else lh_r_nat))) /\
        ~MEM op [lh_r_quot;lh_r_mk;lh_r_qind;lh_r_qlift] /\
        ~MEM op lh_text_roles /\ ~MEM op lh_nat_roles /\ ~MEM op lh_bool_roles`;
  lh_check "LH_ARITHMETIC_INSTALL" LH_ARITHMETIC_INSTALL
    `!k:num->A->bool v e out op c en bt.
    oc_sizes k /\ lh_present e lh_nat_roles /\ (lh_compare op ==> lh_present e lh_bool_roles) /\
    ~MEM op lh_text_roles /\ ~MEM op lh_nat_roles /\ ~MEM op lh_bool_roles /\
    (!p. ~(p = op) ==> !i. MEM (lh_roleof p i) out <=> MEM (lh_roleof p i) e) /\
    lh_id_of out op = c /\ v (lh_global c []) [] = lh_operation_value k v e en bt op /\
    lh_operations k v e en bt /\ (lh_present e lh_text_roles ==> lh_strings k v e en)
    ==> lh_has_arithmetic k v out`;
  lh_check "LH_ARITHMETIC_CHOSEN" LH_ARITHMETIC_CHOSEN
    `!k:num->A->bool w e op. lh_has_arithmetic k w e /\ lh_present e lh_nat_roles
    ==> ?en bt. lh_operations k w e en bt /\
                (lh_present e lh_text_roles ==> lh_strings k w e en) /\
                lh_arithmetic_choice k w e op = lh_operation_value k w e en bt op`;
  lh_check "LH_ARITHMETIC_AGREE" LH_ARITHMETIC_AGREE
    `!k:num->A->bool w v e op en bt.
    lh_agrees (lh_vocab e) w v /\ lh_present e lh_nat_roles /\
    lh_operations k w e en bt /\ (lh_present e lh_text_roles ==> lh_strings k w e en)
    ==> lh_operations k v e en bt /\ (lh_present e lh_text_roles ==> lh_strings k v e en) /\
        lh_operation_value k v e en bt op = lh_operation_value k w e en bt op /\
        (!c. lh_nat_peer e c ==> v (lh_global c [1]) = w (lh_global c [1])) /\
        lh_val v e lh_r_nat = lh_val w e lh_r_nat`;
  lh_check "LH_ARITHMETIC_VALUE" LH_ARITHMETIC_VALUE
    `!k:num->A->bool v e en bt op r d.
    oc_sizes k /\ lh_operations k v e en bt /\ (lh_compare op ==> lh_present e lh_bool_roles)
    ==> lh_operation_value k v e en bt op IN
        lh_el k (lh_eval k v r d (lh_arr_tm (lh_sym e lh_r_nat) (lh_arr_tm (lh_sym e lh_r_nat)
           (lh_sym e (if lh_compare op then lh_r_bool else lh_r_nat)))))`;
  lh_check "LH_EXTENDED_ARITHMETIC" LH_EXTENDED_ARITHMETIC
    `!k:num->A->bool raw next limit l v out op c.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ty = lh_arr_tm (lh_sym e lh_r_nat) (lh_arr_tm (lh_sym e lh_r_nat)
              (lh_sym e (if lh_compare op then lh_r_bool else lh_r_nat))) in
    lh_arithmetic_prefix k raw handler limit l /\
    (!old w t. lh_inductive_record t ==> next old w t = w) /\
    lh_present e lh_nat_roles /\ (lh_compare op ==> lh_present e lh_bool_roles) /\
    ~MEM op lh_text_roles /\ ~MEM op lh_nat_roles /\ ~MEM op lh_bool_roles /\
    (!p. ~(p = op) ==> !i. MEM (lh_roleof p i) out <=> MEM (lh_roleof p i) e) /\
    lh_id_of out op = c /\ lh_agrees (lh_vocab e) w v /\
    v (lh_global c []) [] = lh_arithmetic_choice k w e op
    ==> lh_has_arithmetic k v out /\
        (!r d. v (lh_global c []) [] IN lh_el k (lh_eval k v r d ty)) /\
        (!x r d. lh_catalog e op c x ==> v (lh_global c []) [] = lh_eval k v r d x)`;
  lh_check "LH_HISTORY_ARITHMETIC" LH_HISTORY_ARITHMETIC
    `!k:num->A->bool raw next limit l t op c n a b.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ MEM op lh_ops /\
    (!old w t. lh_inductive_record t ==> next old w t = w) /\
    next e w t = lh_put w (lh_global c []) (lh_arithmetic_choice k w e op)
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`;
  lh_check "LH_PRIMITIVE_AT" LH_PRIMITIVE_AT
    `!k:num->A->bool fallback e w t op c n a b.
    FST t = lh_builtin op c n a b ==>
      lh_primitive_update k fallback e w t =
      if MEM op lh_ops then lh_put w (lh_global c []) (lh_arithmetic_choice k w e op)
      else fallback e w t`;
  lh_check "LH_PRIMITIVE_BLOCK" LH_PRIMITIVE_BLOCK
    `!k:num->A->bool fallback e w t.
    lh_inductive_record t ==> lh_primitive_update k fallback e w t = w`;
  lh_check "LH_PRIMITIVE_ROLES" LH_PRIMITIVE_ROLES
    `!k:num->A->bool fallback e w t ks cs.
    FST t = lh_designation ks cs ==> lh_primitive_update k fallback e w t = lh_role_update k e w t`;
  lh_check "LH_ARITHMETIC_ADVANCE" LH_ARITHMETIC_ADVANCE
    `!k:num->A->bool raw fallback limit l t.
    let handler = lh_block_handler k (lh_primitive_update k fallback) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    lh_raw_test k w raw (lh_contribution t) (FST t) /\ lh_arithmetic_record t
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`;
  lh_check "LH_ACCEPTED_RUN" LH_ACCEPTED_RUN
    `!l k:num->A->bool raw handler limit ok xs.
    let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
    lh_arithmetic_prefix k raw handler limit xs /\ lh_program lh_catalog limit e l /\
    lh_ax k raw handler e w l /\ ALL ok l /\
    (!ys t. let old = lh_record_run [] ys and v = lh_prefix_table k raw handler ys in
      lh_arithmetic_prefix k raw handler limit ys /\ lh_step_check lh_catalog limit old t /\
      lh_raw_test k v raw (lh_contribution t) (FST t) /\ ok t
      ==> lh_arithmetic_prefix k raw handler limit (APPEND ys [t]))
    ==> lh_arithmetic_prefix k raw handler limit (APPEND xs l)`;
  lh_check "LH_ACCEPTED_RESULT" LH_ACCEPTED_RESULT
    `!k:num->A->bool raw next limit ok l.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ax k raw handler [] (lh_initial k) l /\
    ALL ok l /\
    (!ys t. let old = lh_record_run [] ys and v = lh_prefix_table k raw handler ys in
      lh_arithmetic_prefix k raw handler limit ys /\ lh_step_check lh_catalog limit old t /\
      lh_raw_test k v raw (lh_contribution t) (FST t) /\ ok t
      ==> lh_arithmetic_prefix k raw handler limit (APPEND ys [t]))
    ==> lh_arithmetic_prefix k raw handler limit l /\ lh_live k e w /\
        lh_predicate_complete k w e /\
        (!m r cap g x y t. lh_derives e m r cap (lh_eq g x y t) ==> lh_holds k w r g x y t) /\
        (!xs ys. l = APPEND xs ys ==>
          lh_arithmetic_prefix k raw handler limit xs /\
          lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs) w)`;
  lh_check "LH_ARITHMETIC_HISTORY_SOUND" LH_ARITHMETIC_HISTORY_SOUND
    `!k:num->A->bool raw limit l.
    let handler = lh_block_handler k (lh_primitive_update k (\e w t. w)) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ax k raw handler [] (lh_initial k) l /\
    ALL lh_arithmetic_record l
    ==> lh_arithmetic_prefix k raw handler limit l /\ lh_live k e w /\
        lh_predicate_complete k w e /\
        (!m r cap g x y t. lh_derives e m r cap (lh_eq g x y t) ==> lh_holds k w r g x y t) /\
        (!xs ys. l = APPEND xs ys ==>
          lh_arithmetic_prefix k raw handler limit xs /\
          lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs) w)`;;
