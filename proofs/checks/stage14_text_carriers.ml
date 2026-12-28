(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_TEXT_PROFILE; LH_TEXT_LABEL; LH_TEXT_NODE;
     LH_TEXT_TYPE; LH_CHARACTER_TYPE; LH_CHARACTER;
     LH_STRING_TYPE; LH_ENCODE_TEXT; LH_READ_TEXT;
     LH_TO_CHARACTER; LH_TO_STRING; LH_TEXT_CONVERSIONS;
     LH_NORMAL_SCALARS; LH_BYTE_VALUE; LH_CHARACTER_LIST;
     LH_TEXT_STAGES; LH_TEXT_NODES_SMALL; LH_TEXT_DATA;
     LH_TEXT_TYPE_LAWS; LH_TEXT_NODE_EQ; LH_TEXT_NODE_OWNER;
     LH_TEXT_TYPES; LH_SCALAR_ZERO; LH_TEXT_PACKED;
     LH_CHARACTER_MAP; LH_ENCODE_TEXT_IN; LH_ENCODE_TEXT_EQ;
     LH_READ_TEXT_LEGAL; LH_READ_TEXT_AT; LH_TEXT_FUNCTION;
     LH_TO_CHARACTER_LAWS; LH_TO_STRING_LAWS; LH_NORMAL_SCALAR_LAWS;
     LH_BYTE_VALUE_AT; LH_HISTORY_CHARACTER_LIST; LH_EXPAND_SCALARS;
     LH_TEXT_CONVERSION_LAWS; LH_TEXT_IMPLEMENTED; LH_HISTORY_STRINGS] in
  if List.length results <> 39 || List.length (List.sort_uniq compare results) <> 39
  then failwith "stage 14 text_carriers inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 text_carriers result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_TEXT_STAGES" LH_TEXT_STAGES
    `!k:num->A->bool c. oc_sizes k
    ==> lh_profile k 1 (lh_text_profile k) /\ lh_text_profile k IN lh_stage k 1 /\
        lh_family k c [] 0 1 IN lh_stage k 1 /\ lh_text_label k c IN lh_stage k 1`;
  lh_check "LH_TEXT_NODES_SMALL" LH_TEXT_NODES_SMALL
    `!k:num->A->bool c s. oc_sizes k ==> lh_small k 1 (IMAGE (lh_text_node k c) s)`;
  lh_check "LH_TEXT_DATA" LH_TEXT_DATA
    `!k:num->A->bool c s. oc_sizes k ==>
    lh_data k 1 (lh_tag k 9 [lh_family k c [] 0 1; lh_text_profile k])
       (lh_code k {}) (lh_code k (IMAGE (lh_text_node k c) s))`;
  lh_check "LH_TEXT_TYPE_LAWS" LH_TEXT_TYPE_LAWS
    `!k:num->A->bool c s. oc_sizes k
    ==> lh_text_type k c s IN lh_class k 1 /\
        lh_el k (lh_text_type k c s) = IMAGE (lh_text_node k c) s`;
  lh_check "LH_TEXT_NODE_EQ" LH_TEXT_NODE_EQ
    `!k:num->A->bool c ns ms. oc_sizes k
    ==> (lh_text_node k c ns = lh_text_node k c ms <=> ns = ms)`;
  lh_check "LH_TEXT_NODE_OWNER" LH_TEXT_NODE_OWNER
    `!k:num->A->bool c ns. oc_sizes k ==>
    lh_public_node k (lh_text_node k c ns) c 0 (MAP (lh_nat k) ns)`;
  lh_check "LH_TEXT_TYPES" LH_TEXT_TYPES
    `!k:num->A->bool c. oc_sizes k ==>
    lh_character_type k c IN lh_class k 1 /\ lh_string_type k c IN lh_class k 1 /\
    (!n. lh_character k c n IN lh_el k (lh_character_type k c) <=> lh_scalar n) /\
    (!ns. lh_text_node k c ns IN lh_el k (lh_string_type k c) <=> ALL lh_scalar ns) /\
    (!m n. lh_character k c m = lh_character k c n <=> m = n)`;
  lh_check "LH_SCALAR_ZERO" LH_SCALAR_ZERO
    `lh_scalar 0`;
  lh_check "LH_TEXT_PACKED" LH_TEXT_PACKED
    `!ns k:num->A->bool c. oc_sizes k ==>
    (ALL (\x. x IN lh_el k (lh_character_type k c)) (MAP (lh_character k c) ns) <=>
     ALL lh_scalar ns)`;
  lh_check "LH_CHARACTER_MAP" LH_CHARACTER_MAP
    `!k:num->A->bool c ns ms. oc_sizes k ==>
    (MAP (lh_character k c) ns = MAP (lh_character k c) ms <=> ns = ms)`;
  lh_check "LH_ENCODE_TEXT_IN" LH_ENCODE_TEXT_IN
    `!k:num->A->bool c owner l z f ns.
    oc_sizes k /\ lh_list_model k 0 (lh_character_type k c) owner l z f /\ ALL lh_scalar ns
    ==> lh_encode_text k c z f ns IN lh_el k l`;
  lh_check "LH_ENCODE_TEXT_EQ" LH_ENCODE_TEXT_EQ
    `!k:num->A->bool c owner l z f ns ms.
    oc_sizes k /\ lh_list_model k 0 (lh_character_type k c) owner l z f /\
    ALL lh_scalar ns /\ ALL lh_scalar ms
    ==> (lh_encode_text k c z f ns = lh_encode_text k c z f ms <=> ns = ms)`;
  lh_check "LH_READ_TEXT_LEGAL" LH_READ_TEXT_LEGAL
    `!k:num->A->bool c z f x. ALL lh_scalar (lh_read_text k c z f x)`;
  lh_check "LH_READ_TEXT_AT" LH_READ_TEXT_AT
    `!k:num->A->bool c owner l z f ns.
    oc_sizes k /\ lh_list_model k 0 (lh_character_type k c) owner l z f /\ ALL lh_scalar ns
    ==> lh_read_text k c z f (lh_encode_text k c z f ns) = ns`;
  lh_check "LH_TEXT_FUNCTION" LH_TEXT_FUNCTION
    `!k:num->A->bool a b p. oc_sizes k /\ a IN lh_class k 1 /\ b IN lh_class k 1 /\
    (!x. x IN lh_el k a ==> p x IN lh_el k b)
    ==> lh_lam k a p IN lh_el k (lh_arrow k a b) /\
        (!x. x IN lh_el k a ==> lh_app k (lh_lam k a p) x = p x)`;
  lh_check "LH_TO_CHARACTER_LAWS" LH_TO_CHARACTER_LAWS
    `!k:num->A->bool c a en.
    oc_sizes k /\ a IN lh_class k 1 /\ lh_coords (lh_el k a) en
    ==> lh_to_character k c a en IN lh_el k (lh_arrow k a (lh_character_type k c)) /\
        (!n. lh_app k (lh_to_character k c a en) (en n) =
             lh_character k c (if lh_scalar n then n else 0))`;
  lh_check "LH_TO_STRING_LAWS" LH_TO_STRING_LAWS
    `!k:num->A->bool c s owner l z f.
    oc_sizes k /\ lh_list_model k 0 (lh_character_type k c) owner l z f
    ==> lh_to_string k c s l z f IN lh_el k (lh_arrow k l (lh_string_type k s)) /\
        (!ns. ALL lh_scalar ns ==>
          lh_app k (lh_to_string k c s l z f) (lh_encode_text k c z f ns) =
          lh_text_node k s ns)`;
  lh_check "LH_NORMAL_SCALAR_LAWS" LH_NORMAL_SCALAR_LAWS
    `!ns. ALL lh_scalar (lh_normal_scalars ns) /\
        (ALL lh_scalar ns ==> lh_normal_scalars ns = ns)`;
  lh_check "LH_BYTE_VALUE_AT" LH_BYTE_VALUE_AT
    `!k:num->A->bool e bs ns. lh_decode_bytes bs ns ==>
    lh_byte_value k e bs = lh_text_node k (lh_id_of e lh_r_str) ns`;
  lh_check "LH_HISTORY_CHARACTER_LIST" LH_HISTORY_CHARACTER_LIST
    `!k:num->A->bool y l limit.
    let e = lh_record_run [] l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ctor_data k y e /\
    lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
    MEM (lh_checked (lh_id_of e lh_r_list) [0]) e /\
    lh_val y e lh_r_char = lh_character_type k (lh_id_of e lh_r_char)
    ==> lh_character_list k y e`;
  lh_check "LH_EXPAND_SCALARS" LH_EXPAND_SCALARS
    `!k:num->A->bool w e en.
    oc_sizes k /\ lh_numbers k w e en /\ lh_text_conversions k w e en
    ==> !ns. lh_scalar_list k w e en ns =
      lh_encode_text k (lh_id_of e lh_r_char) (lh_list_at_char k w e lh_r_nil)
                     (lh_list_at_char k w e lh_r_cons) (lh_normal_scalars ns)`;
  lh_check "LH_TEXT_CONVERSION_LAWS" LH_TEXT_CONVERSION_LAWS
    `!k:num->A->bool w e en.
    oc_sizes k /\ lh_numbers k w e en /\ lh_character_list k w e /\
    lh_text_conversions k w e en
    ==> lh_val w e lh_r_ofnat IN lh_el k (lh_arrow k (lh_val w e lh_r_nat) (lh_val w e lh_r_char)) /\
        lh_val w e lh_r_oflist IN lh_el k (lh_arrow k (lh_list_at_char k w e lh_r_list)
                                                (lh_val w e lh_r_str)) /\
        (!bs. lh_byte_value k e bs = lh_app k (lh_val w e lh_r_oflist)
                                    (lh_scalar_list k w e en (lh_scalars bs)))`;
  lh_check "LH_TEXT_IMPLEMENTED" LH_TEXT_IMPLEMENTED
    `!k:num->A->bool w e en.
    oc_sizes k /\ lh_numbers k w e en /\ lh_character_list k w e /\
    lh_text_conversions k w e en /\
    (!bs. w (lh_bytes bs) [] = lh_byte_value k e bs)
    ==> lh_strings k w e en`;
  lh_check "LH_HISTORY_STRINGS" LH_HISTORY_STRINGS
    `!k:num->A->bool w l limit en.
    let e = lh_record_run [] l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ctor_data k w e /\
    lh_present e lh_text_roles /\ lh_numbers k w e en /\
    lh_text_conversions k w e en /\
    (!bs. w (lh_bytes bs) [] = lh_byte_value k e bs)
    ==> lh_strings k w e en`;;
