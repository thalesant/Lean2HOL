(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_QUOTIENT_INPUTS; LH_QUOTIENT_OPERATION; LH_QUOTIENT_ENTRIES;
     LH_QUOTIENT_TABLE; LH_QUOTIENT_UPDATE; LH_COMBINED_UPDATE;
     LH_SUPPLIED_BIND; LH_QUOT_AT; LH_RESPECT_EVALUATED;
     LH_Q_METHOD_EVALUATED; LH_QUOTIENT_TYPED; LH_SUPPLIED_START;
     LH_Q_MK_DOMAIN; LH_Q_IND_DOMAIN; LH_Q_LIFT_DOMAIN;
     LH_QUOTIENT_BASIC_VALUES; LH_QUOTIENT_INPUTS_AT; LH_QUOTIENT_SUPPLIED;
     LH_QUOTIENT_MAJORS; LH_QUOTIENT_DOMAINS; LH_QUOTIENT_ENTRIES_AGREE;
     LH_QUOTIENT_CALLERS; LH_QUOTIENT_TABLE_AGREES; LH_QUOTIENT_EXCLUDES;
     LH_QUOTIENT_UPDATE_AT; LH_COMBINED_ENTRIES; LH_QUOTIENT_ENTRIES_NEXT;
     LH_QUOTIENT_GRANTED_VALUE; LH_BUILTIN_GRANTS; LH_NUMBERS_EQUAL;
     LH_KEEP_STRINGS; LH_AFTER_QUOTIENT; LH_HISTORY_QUOTIENT;
     LH_PRIMITIVE_PARTITION; LH_HISTORY_BUILTIN; LH_COMBINED_ADVANCE;
     LH_COMBINED_HISTORY_SOUND] in
  if List.length results <> 37 || List.length (List.sort_uniq compare results) <> 37
  then failwith "stage 14 combined_history inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 combined_history result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_SUPPLIED_BIND" LH_SUPPLIED_BIND
    `!k:num->A->bool w r d s us a b x xs t.
    lh_supplied k w r d (lh_sub s (lh_inst (lh_actuals us) (lh_pi_tm a b))) (CONS x xs) t <=>
    lh_eval k w r d x IN lh_el k (lh_eval k w (lh_from_list (MAP (lh_leval r) us))
        (lh_eval k w r d o s) a) /\
    lh_supplied k w r d (lh_sub (lh_push x s) (lh_inst (lh_actuals us) b)) xs t`;
  lh_check "LH_QUOT_AT" LH_QUOT_AT
    `!k:num->A->bool i a r.
    oc_sizes k /\ a IN lh_class k i /\ r IN lh_el k (lh_reltype k a)
    ==> lh_app k (lh_app k (lh_quot_value k i) a) r = lh_quot k i a r`;
  lh_check "LH_RESPECT_EVALUATED" LH_RESPECT_EVALUATED
    `!k:num->A->bool w:lh_symbol->A list->A e r a b f d.
    oc_sizes k /\ lh_quotient_inputs k w e lh_r_qlift r /\ a IN lh_class k (r 0) /\
    b IN lh_class k (r 1) /\ f IN lh_el k (lh_arrow k a b)
    ==> lh_pi k a (\x. lh_pi k a (\y. lh_arrow k (lh_twice k d x y)
        (lh_app k (lh_app k (lh_app k (w (lh_global (lh_id_of e lh_r_identity) [r 1]) [])
             b) (lh_app k f x)) (lh_app k f y)))) = lh_respect_code k a d f`;
  lh_check "LH_Q_METHOD_EVALUATED" LH_Q_METHOD_EVALUATED
    `!k:num->A->bool i a d b.
    oc_sizes k /\ a IN lh_class k i /\ d IN lh_el k (lh_reltype k a)
    ==> lh_pi k a (\x. lh_app k b
           (lh_app k (lh_app k (lh_app k (lh_mk_value k i) a) d) x)) =
        lh_ind_method k i a d b`;
  lh_check "LH_QUOTIENT_TYPED" LH_QUOTIENT_TYPED
    `!k:num->A->bool w e op n a r u.
    oc_sizes k /\ lh_quotient_inputs k w e op r /\ lh_quot_scheme e op n a
    ==> lh_quotient_operation k op r IN lh_el k (lh_eval k w r u a)`;
  lh_check "LH_SUPPLIED_START" LH_SUPPLIED_START
    `!k:num->A->bool w r d us a xs t.
    lh_supplied k w r d (lh_inst (lh_actuals us) a) xs t ==>
    lh_supplied k w r d (lh_sub lh_var (lh_inst (lh_actuals us) a)) xs t`;
  lh_check "LH_Q_MK_DOMAIN" LH_Q_MK_DOMAIN
    `!k:num->A->bool w e r d u a rel x q t.
    let ev = lh_eval k w r d in
    oc_sizes k /\ lh_quot_scheme e lh_r_mk 1 t /\
    lh_supplied k w r d (lh_inst (lh_actuals [u]) t) [a;rel;x] q
    ==> ev a IN lh_class k (lh_leval r u) /\
        ev rel IN lh_el k (lh_reltype k (ev a)) /\ ev x IN lh_el k (ev a)`;
  lh_check "LH_Q_IND_DOMAIN" LH_Q_IND_DOMAIN
    `!k:num->A->bool w e r d u a rel b h z q t.
    let ev = lh_eval k w r d and i = lh_leval r u in
    oc_sizes k /\ lh_quot_scheme e lh_r_qind 1 t /\
    lh_quotient_inputs k w e lh_r_qind (lh_from_list [i]) /\
    lh_supplied k w r d (lh_inst (lh_actuals [u]) t) [a;rel;b;h;z] q
    ==> ev b IN lh_el k (lh_arrow k (lh_quot k i (ev a) (ev rel)) (lh_sort k 0)) /\
        ev h IN lh_el k (lh_ind_method k i (ev a) (ev rel) (ev b))`;
  lh_check "LH_Q_LIFT_DOMAIN" LH_Q_LIFT_DOMAIN
    `!k:num->A->bool w e r d u v a rel b l h z q t.
    let ev = lh_eval k w r d and i = lh_leval r u and j = lh_leval r v in
    oc_sizes k /\ lh_quot_scheme e lh_r_qlift 2 t /\
    lh_quotient_inputs k w e lh_r_qlift (lh_from_list [i;j]) /\
    lh_supplied k w r d (lh_inst (lh_actuals [u;v]) t) [a;rel;b;l;h;z] q
    ==> ev b IN lh_class k j /\ ev l IN lh_el k (lh_arrow k (ev a) (ev b)) /\
        ev h IN lh_el k (lh_respect_code k (ev a) (ev rel) (ev l))`;
  lh_check "LH_QUOTIENT_BASIC_VALUES" LH_QUOTIENT_BASIC_VALUES
    `!k:num->A->bool w e. lh_quotient_entries k w e ==>
    (!i. lh_present e [lh_r_quot] /\ MEM (lh_checked (lh_id_of e lh_r_quot) [i]) e ==>
         w (lh_global (lh_id_of e lh_r_quot) [i]) [] = lh_quot_value k i) /\
    (!i. lh_present e [lh_r_mk] /\ MEM (lh_checked (lh_id_of e lh_r_mk) [i]) e ==>
         w (lh_global (lh_id_of e lh_r_mk) [i]) [] = lh_mk_value k i)`;
  lh_check "LH_QUOTIENT_INPUTS_AT" LH_QUOTIENT_INPUTS_AT
    `!k:num->A->bool w l limit op n t r.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_ctor_data k w e /\ lh_quotient_entries k w e /\
    lh_quot_scheme e op n t /\ lh_reads (lh_vocab e) r t
    ==> lh_quotient_inputs k w e op r`;
  lh_check "LH_QUOTIENT_SUPPLIED" LH_QUOTIENT_SUPPLIED
    `!k:num->A->bool w l limit m r cap d op us xs out.
    let e = lh_record_run [] l and ns = MAP (lh_leval r) us in
    lh_program lh_catalog limit [] l /\ lh_ctor_data k w e /\ lh_quotient_entries k w e /\
    MEM op lh_quotient_roles /\ lh_present e [op] /\
    lh_supplied_prefix k w e m r cap d (lh_id_of e op) us xs out
    ==> w (lh_global (lh_id_of e op) ns) [] = lh_quotient_operation k op (lh_from_list ns) /\
        lh_quotient_inputs k w e op (lh_from_list ns) /\
        ?t. lh_quot_scheme e op (LENGTH ns) t /\
            lh_supplied k w r d (lh_inst (lh_actuals us) t) xs out`;
  lh_check "LH_QUOTIENT_MAJORS" LH_QUOTIENT_MAJORS
    `!e f. lh_qmajor e f ==>
    lh_present e [lh_r_mk] /\
    (!u a rel b h. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;b;h] ==>
       lh_present e [lh_r_qind]) /\
    (!u v a rel b l h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;h] ==>
       lh_present e [lh_r_qlift])`;
  lh_check "LH_QUOTIENT_DOMAINS" LH_QUOTIENT_DOMAINS
    `!k:num->A->bool w l limit m r cap.
    let e = lh_record_run [] l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ctor_data k w e /\
    lh_quotient_entries k w e ==> lh_q_domains k w e m r cap`;
  lh_check "LH_QUOTIENT_ENTRIES_AGREE" LH_QUOTIENT_ENTRIES_AGREE
    `!k:num->A->bool w e v.
    lh_quotient_entries k w e /\ lh_agrees (lh_vocab e) w v ==>
    lh_quotient_entries k v e`;
  lh_check "LH_QUOTIENT_CALLERS" LH_QUOTIENT_CALLERS
    `!k:num->A->bool w l limit.
    let e = lh_record_run [] l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ctor_data k w e /\
    lh_quotient_entries k w e
    ==> !v m r cap. lh_agrees (lh_vocab e) w v ==> lh_q_domains k v e m r cap`;
  lh_check "LH_QUOTIENT_TABLE_AGREES" LH_QUOTIENT_TABLE_AGREES
    `!k:num->A->bool w e t op c. (!ns. ~(lh_global c ns IN lh_vocab e))
    ==> lh_agrees (lh_vocab e) w (lh_quotient_table k w t op c)`;
  lh_check "LH_QUOTIENT_EXCLUDES" LH_QUOTIENT_EXCLUDES
    `!op. MEM op lh_quotient_roles ==>
    ~lh_base_role op /\ ~MEM op lh_ops /\ ~MEM op lh_text_ops /\
    ~MEM op lh_nat_roles /\ ~MEM op lh_bool_roles /\ ~MEM op lh_text_roles`;
  lh_check "LH_QUOTIENT_UPDATE_AT" LH_QUOTIENT_UPDATE_AT
    `!k:num->A->bool e w t op c n a b.
    FST t = lh_builtin op c n a b /\ MEM op lh_quotient_roles ==>
      lh_combined_update k e w t = lh_quotient_table k w t op c`;
  lh_check "LH_COMBINED_ENTRIES" LH_COMBINED_ENTRIES
    `!k:num->A->bool raw limit l.
    let handler = lh_block_handler k (lh_combined_update k) in
    let e = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    lh_table_history k raw handler limit l ==> lh_quotient_entries k v e`;
  lh_check "LH_QUOTIENT_ENTRIES_NEXT" LH_QUOTIENT_ENTRIES_NEXT
    `!k:num->A->bool raw limit l t.
    let handler = lh_block_handler k (lh_combined_update k) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    lh_agrees (lh_vocab e) w (lh_advance k raw handler e w t)
    ==> lh_quotient_entries k w e /\
        lh_quotient_entries k (lh_advance k raw handler e w t) (lh_record_out e t)`;
  lh_check "LH_QUOTIENT_GRANTED_VALUE" LH_QUOTIENT_GRANTED_VALUE
    `!k:num->A->bool w l limit op c ns a d.
    let e = lh_record_run [] l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ctor_data k w e /\
    lh_quotient_entries k w e /\ MEM op lh_quotient_roles /\
    MEM (lh_roleof op c) e /\ MEM (lh_checked c ns) e /\ MEM (lh_sig c (LENGTH ns) a) e
    ==> w (lh_global c ns) [] IN lh_el k (lh_eval k w (lh_from_list ns) d a)`;
  lh_check "LH_BUILTIN_GRANTS" LH_BUILTIN_GRANTS
    `!e t op c n a b s.
    let out = lh_record_out e t in
    lh_backs e t s /\ FST t = lh_builtin op c n a b ==>
    MEM (lh_roleof op c) out /\ MEM (lh_checked c (list_of_seq s n)) out /\ MEM (lh_sig c n a) out`;
  lh_check "LH_NUMBERS_EQUAL" LH_NUMBERS_EQUAL
    `!k:num->A->bool v e out en en'.
    lh_numbers k v e en /\ lh_numbers k v out en' ==> en = en'`;
  lh_check "LH_KEEP_STRINGS" LH_KEEP_STRINGS
    `!k:num->A->bool w l limit v out op.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_has_arithmetic k w e /\ lh_agrees (lh_vocab e) w v /\
    ~MEM op lh_nat_roles /\ ~MEM op lh_text_roles /\
    (!p. ~(p = op) ==> !i. MEM (lh_roleof p i) out <=> MEM (lh_roleof p i) e)
    ==> !en. lh_numbers k v out en /\ lh_present out lh_text_roles ==> lh_strings k v out en`;
  lh_check "LH_AFTER_QUOTIENT" LH_AFTER_QUOTIENT
    `!k:num->A->bool v l limit t op c n a b.
    let e = lh_record_run [] l in
    let out = lh_record_out e t in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ MEM op lh_quotient_roles /\ b = lh_postulate /\
    lh_ctor_data k v out /\ lh_quotient_entries k v out
    ==> (!u m r cap. lh_agrees (lh_vocab out) v u ==> lh_q_domains k u out m r cap) /\
        (!s d. lh_backs e t s ==>
          let ns = list_of_seq s n in
          v (lh_global c ns) [] IN lh_el k (lh_eval k v (lh_from_list ns) d a) /\
          (!x. b = lh_open_def x ==> v (lh_global c ns) [] = lh_eval k v (lh_from_list ns) d x))`;
  lh_check "LH_HISTORY_QUOTIENT" LH_HISTORY_QUOTIENT
    `!k:num->A->bool raw limit l t op c n a b.
    let handler = lh_block_handler k (lh_combined_update k) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ MEM op lh_quotient_roles
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`;
  lh_check "LH_PRIMITIVE_PARTITION" LH_PRIMITIVE_PARTITION
    `!e op n a. lh_prim_scheme e op n a
    ==> MEM op lh_ops \/ MEM op lh_text_ops \/ MEM op lh_quotient_roles`;
  lh_check "LH_HISTORY_BUILTIN" LH_HISTORY_BUILTIN
    `!k:num->A->bool raw limit l t op c n a b.
    let handler = lh_block_handler k (lh_combined_update k) in
    let e = lh_record_run [] l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`;
  lh_check "LH_COMBINED_ADVANCE" LH_COMBINED_ADVANCE
    `!k:num->A->bool raw limit l t.
    let handler = lh_block_handler k (lh_combined_update k) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    lh_raw_test k w raw (lh_contribution t) (FST t)
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`;
  lh_check "LH_COMBINED_HISTORY_SOUND" LH_COMBINED_HISTORY_SOUND
    `!k:num->A->bool raw limit l.
    let handler = lh_block_handler k (lh_combined_update k) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ax k raw handler [] (lh_initial k) l
    ==> lh_arithmetic_prefix k raw handler limit l /\ lh_live k e w /\
        lh_predicate_complete k w e /\
        (!m r cap g x y t. lh_derives e m r cap (lh_eq g x y t) ==> lh_holds k w r g x y t) /\
        (!xs ys. l = APPEND xs ys ==>
          lh_arithmetic_prefix k raw handler limit xs /\
          lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs) w)`;;
