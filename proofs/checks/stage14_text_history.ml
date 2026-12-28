(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_TABLE_HISTORY; LH_TEXT_OPS; LH_TEXT_VALUE;
     LH_TEXT_TABLE; LH_TEXT_UPDATE; LH_TEXT_ENTRIES;
     LH_TEXT_RECORD; LH_PREFIX_OF_SNOC; LH_TABLE_HISTORY_STEP;
     LH_TABLE_HISTORY_AT; LH_BUILTIN_ACCESS; LH_TEXT_SCHEME;
     LH_TEXT_TABLE_AGREES; LH_LIST_INPUTS; LH_OFNAT_INPUTS;
     LH_TEXT_VALUE_LATER; LH_TEXT_UPDATE_AT; LH_HISTORY_TEXT_VALUE;
     LH_KEEP_OPERATIONS; LH_TEXT_ENTRIES_AT; LH_TEXT_TYPE_ENTRIES;
     LH_TEXT_ENTRIES_FULL; LH_TEXT_TYPE_STATIC; LH_TEXT_VALUE_IN;
     LH_TEXT_ENTRIES_NEXT; LH_TEXT_EXPORT; LH_TEXT_AFTER;
     LH_HISTORY_TEXT; LH_TEXT_ADVANCE; LH_TEXT_HISTORY_SOUND] in
  if List.length results <> 30 || List.length (List.sort_uniq compare results) <> 30
  then failwith "stage 14 text_history inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 text_history result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PREFIX_OF_SNOC" LH_PREFIX_OF_SNOC
    `!l:A list a xs ys. APPEND l [a] = APPEND xs ys
    ==> xs = APPEND l [a] \/ ?zs. l = APPEND xs zs`;
  lh_check "LH_TABLE_HISTORY_STEP" LH_TABLE_HISTORY_STEP
    `!k:num->A->bool raw handler limit l t.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    lh_agrees (lh_vocab e) w (lh_advance k raw handler e w t)
    ==> lh_table_history k raw handler limit (APPEND l [t])`;
  lh_check "LH_TABLE_HISTORY_AT" LH_TABLE_HISTORY_AT
    `!k:num->A->bool raw handler limit l xs t ys.
    let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
    let out = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    lh_table_history k raw handler limit l /\ l = APPEND xs (CONS t ys)
    ==> lh_program lh_catalog limit [] xs /\ lh_stable_roles e out /\
        lh_agrees (lh_vocab e) w v /\
        lh_agrees (lh_vocab (lh_record_out e t)) (lh_advance k raw handler e w t) v`;
  lh_check "LH_BUILTIN_ACCESS" LH_BUILTIN_ACCESS
    `!k:num->A->bool raw next limit l op c ns.
    let handler = lh_block_handler k next in
    let out = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    lh_table_history k raw handler limit l /\ ~lh_base_role op /\
    MEM (lh_roleof op c) out /\ (ns = [] \/ MEM (lh_checked c ns) out)
    ==> ?xs t ys n a b.
        let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
        l = APPEND xs (CONS t ys) /\ FST t = lh_builtin op c n a b /\
        lh_program lh_catalog limit [] xs /\ lh_prepared e /\ lh_indexed e /\
        lh_step_check lh_catalog limit e t /\ lh_prim_scheme e op n a /\
        lh_stable_roles e out /\ lh_agrees (lh_vocab e) w v /\
        v (lh_global c ns) [] = next e w t (lh_global c ns) []`;
  lh_check "LH_TEXT_SCHEME" LH_TEXT_SCHEME
    `!e op n a. MEM op lh_text_ops /\ lh_prim_scheme e op n a ==>
    n = 0 /\ ~lh_base_role op /\ ~MEM op lh_ops /\ MEM op lh_text_roles /\
    ~MEM op lh_nat_roles /\ ~MEM op lh_bool_roles /\
    ~MEM op [lh_r_quot;lh_r_mk;lh_r_qind;lh_r_qlift] /\
    ((op = lh_r_char /\ a = lh_type_one) \/
     (op = lh_r_str /\ a = lh_type_one) \/
     (op = lh_r_ofnat /\ lh_present e (CONS lh_r_char lh_nat_roles) /\
       a = lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_char)) \/
     (op = lh_r_oflist /\ lh_present e [lh_r_list;lh_r_nil;lh_r_cons;lh_r_str;lh_r_char] /\
       a = lh_arr_tm (lh_call (lh_id_of e lh_r_list) [lh_zero] [lh_sym e lh_r_char])
                     (lh_sym e lh_r_str)))`;
  lh_check "LH_TEXT_TABLE_AGREES" LH_TEXT_TABLE_AGREES
    `!k:num->A->bool e w out c v.
    ~lh_present e lh_text_roles /\ ~(lh_global c [] IN lh_vocab e)
    ==> lh_agrees (lh_vocab e) w (lh_text_table k w out (c,v))`;
  lh_check "LH_LIST_INPUTS" LH_LIST_INPUTS
    `!e out w:lh_symbol->A list->A v.
    lh_stable_roles e out /\ lh_agrees (lh_vocab e) w v /\
    lh_present e [lh_r_list;lh_r_nil;lh_r_cons;lh_r_str;lh_r_char] /\
    (!op. MEM op [lh_r_list;lh_r_nil;lh_r_cons] ==> MEM (lh_checked (lh_id_of e op) [0]) e)
    ==> lh_id_of out lh_r_char = lh_id_of e lh_r_char /\
        lh_id_of out lh_r_str = lh_id_of e lh_r_str /\
        (!k:num->A->bool op. MEM op [lh_r_list;lh_r_nil;lh_r_cons] ==>
           lh_list_at_char k v out op = lh_list_at_char k w e op)`;
  lh_check "LH_OFNAT_INPUTS" LH_OFNAT_INPUTS
    `!e out w:lh_symbol->A list->A v.
    lh_stable_roles e out /\ lh_agrees (lh_vocab e) w v /\
    lh_present e (CONS lh_r_char lh_nat_roles)
    ==> lh_id_of out lh_r_char = lh_id_of e lh_r_char /\
        lh_val v out lh_r_nat = lh_val w e lh_r_nat /\
        (\n. v (lh_number n) []) = (\n. w (lh_number n) [])`;
  lh_check "LH_TEXT_VALUE_LATER" LH_TEXT_VALUE_LATER
    `!k:num->A->bool xs limit t op c n a b w v out.
    let e = lh_record_run [] xs in
    lh_program lh_catalog limit [] xs /\ lh_prepared e /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ lh_prim_scheme e op n a /\ MEM op lh_text_ops /\
    lh_stable_roles e out /\ lh_agrees (lh_vocab e) w v
    ==> lh_text_value k v out op c = lh_text_value k w e op c`;
  lh_check "LH_TEXT_UPDATE_AT" LH_TEXT_UPDATE_AT
    `!k:num->A->bool fallback e w t op c n a b.
    FST t = lh_builtin op c n a b /\ MEM op lh_text_ops ==>
      lh_primitive_update k (lh_text_update k fallback) e w t =
      lh_text_table k w (lh_record_out e t) (c,lh_text_value k w e op c)`;
  lh_check "LH_HISTORY_TEXT_VALUE" LH_HISTORY_TEXT_VALUE
    `!k:num->A->bool raw fallback limit l op.
    let handler = lh_block_handler k (lh_primitive_update k (lh_text_update k fallback)) in
    let e = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    lh_table_history k raw handler limit l /\ MEM op lh_text_ops /\ lh_present e [op]
    ==> lh_val v e op = lh_text_value k v e op (lh_id_of e op)`;
  lh_check "LH_KEEP_OPERATIONS" LH_KEEP_OPERATIONS
    `!k:num->A->bool w e v out op.
    lh_has_arithmetic k w e /\ lh_agrees (lh_vocab e) w v /\
    ~MEM op lh_ops /\ ~MEM op lh_nat_roles /\ ~MEM op lh_bool_roles /\
    (!p. ~(p = op) ==> !i. MEM (lh_roleof p i) out <=> MEM (lh_roleof p i) e) /\
    (!en. lh_numbers k v out en /\ lh_present out lh_text_roles ==> lh_strings k v out en)
    ==> lh_has_arithmetic k v out`;
  lh_check "LH_TEXT_ENTRIES_AT" LH_TEXT_ENTRIES_AT
    `!k:num->A->bool raw fallback limit l.
    let handler = lh_block_handler k (lh_primitive_update k (lh_text_update k fallback)) in
    lh_table_history k raw handler limit l ==>
    lh_text_entries k (lh_prefix_table k raw handler l) (lh_record_run [] l)`;
  lh_check "LH_TEXT_TYPE_ENTRIES" LH_TEXT_TYPE_ENTRIES
    `!k:num->A->bool w e. lh_text_entries k w e ==>
    (lh_present e [lh_r_char] ==> lh_val w e lh_r_char = lh_character_type k (lh_id_of e lh_r_char)) /\
    (lh_present e [lh_r_str] ==> lh_val w e lh_r_str = lh_string_type k (lh_id_of e lh_r_str))`;
  lh_check "LH_TEXT_ENTRIES_FULL" LH_TEXT_ENTRIES_FULL
    `!k:num->A->bool w e en.
    lh_text_entries k w e /\ lh_present e lh_text_roles /\ lh_numbers k w e en ==>
    lh_text_conversions k w e en`;
  lh_check "LH_TEXT_TYPE_STATIC" LH_TEXT_TYPE_STATIC
    `!e op n a k:num->A->bool w r d s u.
    MEM op lh_text_ops /\ lh_prim_scheme e op n a ==>
    lh_eval k w r d a = lh_eval k w s u a`;
  lh_check "LH_TEXT_VALUE_IN" LH_TEXT_VALUE_IN
    `!k:num->A->bool w l limit t op c n a b r d.
    let e = lh_record_run [] l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_prepared e /\ lh_ctor_data k w e /\
    lh_has_arithmetic k w e /\ lh_text_entries k w e /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ MEM op lh_text_ops /\ lh_prim_scheme e op n a
    ==> lh_text_value k w e op c IN lh_el k (lh_eval k w r d a)`;
  lh_check "LH_TEXT_ENTRIES_NEXT" LH_TEXT_ENTRIES_NEXT
    `!k:num->A->bool raw fallback limit l t.
    let handler = lh_block_handler k (lh_primitive_update k (lh_text_update k fallback)) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    lh_agrees (lh_vocab e) w (lh_advance k raw handler e w t)
    ==> lh_text_entries k w e /\
        lh_text_entries k (lh_advance k raw handler e w t) (lh_record_out e t)`;
  lh_check "LH_TEXT_EXPORT" LH_TEXT_EXPORT
    `!k:num->A->bool w l limit t op c n a b v.
    let e = lh_record_run [] l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_prepared e /\ lh_ctor_data k w e /\
    lh_has_arithmetic k w e /\ lh_text_entries k w e /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ MEM op lh_text_ops /\ lh_prim_scheme e op n a /\
    lh_agrees (lh_vocab e) w v /\ v (lh_global c []) [] = lh_text_value k w e op c /\
    n = 0 /\ b = lh_postulate
    ==> !s d. lh_backs e t s ==>
        let ns = list_of_seq s n in
        v (lh_global c ns) [] IN lh_el k (lh_eval k v (lh_from_list ns) d a) /\
        (!x. b = lh_open_def x ==> v (lh_global c ns) [] = lh_eval k v (lh_from_list ns) d x)`;
  lh_check "LH_TEXT_AFTER" LH_TEXT_AFTER
    `!k:num->A->bool v l limit t.
    let e = lh_record_run [] l in
    let out = lh_record_out e t in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_step_check lh_catalog limit e t /\
    lh_ctor_data k v out /\ lh_text_entries k v out /\
    (lh_present out lh_text_roles ==> !bs. v (lh_bytes bs) [] = lh_byte_value k out bs)
    ==> !en. lh_numbers k v out en /\ lh_present out lh_text_roles ==> lh_strings k v out en`;
  lh_check "LH_HISTORY_TEXT" LH_HISTORY_TEXT
    `!k:num->A->bool raw fallback limit l t op c n a b.
    let handler = lh_block_handler k (lh_primitive_update k (lh_text_update k fallback)) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ MEM op lh_text_ops
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`;
  lh_check "LH_TEXT_ADVANCE" LH_TEXT_ADVANCE
    `!k:num->A->bool raw fallback limit l t.
    let handler = lh_block_handler k (lh_primitive_update k (lh_text_update k fallback)) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    lh_raw_test k w raw (lh_contribution t) (FST t) /\ lh_text_record t
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`;
  lh_check "LH_TEXT_HISTORY_SOUND" LH_TEXT_HISTORY_SOUND
    `!k:num->A->bool raw limit l.
    let handler = lh_block_handler k (lh_primitive_update k (lh_text_update k (\e w t. w))) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ax k raw handler [] (lh_initial k) l /\
    ALL lh_text_record l
    ==> lh_arithmetic_prefix k raw handler limit l /\ lh_live k e w /\
        lh_predicate_complete k w e /\
        (!m r cap g x y t. lh_derives e m r cap (lh_eq g x y t) ==> lh_holds k w r g x y t) /\
        (!xs ys. l = APPEND xs ys ==>
          lh_arithmetic_prefix k raw handler limit xs /\
          lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs) w)`;;
