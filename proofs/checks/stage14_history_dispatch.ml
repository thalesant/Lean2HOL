(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_ROW_MODES; LH_DISPATCH_TABLES; LH_REGISTERED_HEADER;
     LH_NUMERIC_HEADER; LH_NUMERIC_KEY; LH_SUPPLIED_HEADER_KEY;
     LH_NUMERIC_CARRIER; LH_NUMERIC_ROW; LH_STRUCTURE_TAG;
     LH_STRUCTURE_VALUES; LH_STRUCTURE_MODE_INCLUDES; LH_ROW_MODES_AT;
     LH_DISPATCH_MASK; LH_MEMBER_VIEW; LH_HISTORY_DISPATCH] in
  if List.length results <> 15 || List.length (List.sort_uniq compare results) <> 15
  then failwith "stage 14 history_dispatch inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 history_dispatch result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_REGISTERED_HEADER" LH_REGISTERED_HEADER
    `!l cap m fs nr f.
    lh_program lh_catalog cap [] l /\ MEM (lh_block m fs nr) (lh_record_run [] l) /\ MEM f fs
    ==> MEM (lh_sig (lh_name f) m (lh_header f)) (lh_record_run [] l)`;
  lh_check "LH_NUMERIC_HEADER" LH_NUMERIC_HEADER
    `!l limit c. let public = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_numeric_owner public c
    ==> ?t. MEM (lh_sig c 0 t) public`;
  lh_check "LH_NUMERIC_KEY" LH_NUMERIC_KEY
    `!k:num->A->bool v l limit m r cap f j levels t.
    let public = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_numeric_owner public (lh_name f) /\
    lh_keeps_ctor k v public f j /\
    lh_decl public m r cap (lh_cname (EL j (lh_ctors f))) levels t
    ==> levels = []`;
  lh_check "LH_SUPPLIED_HEADER_KEY" LH_SUPPLIED_HEADER_KEY
    `!k:num->A->bool y old f j n r cap levels t.
    lh_register old /\ lh_keeps_ctor k y old f j /\
    lh_decl old n r cap (lh_cname (EL j (lh_ctors f))) levels t
    ==> lh_global (lh_name f) (MAP (lh_leval r) levels) IN lh_vocab old`;
  lh_check "LH_NUMERIC_CARRIER" LH_NUMERIC_CARRIER
    `!k:num->A->bool v w y l bound old f j m r cap levels t a.
    let public = lh_record_run [] l in
    lh_program lh_catalog bound [] l /\ lh_includes old public /\ lh_register old /\
    lh_agrees (lh_vocab old) v w /\ lh_keeps_ctor k y old f j /\
    lh_keeps_ctor k v public f j /\ lh_numeric_owner public (lh_name f) /\
    lh_decl old m r cap (lh_cname (EL j (lh_ctors f))) levels t /\
    a IN lh_el k (w (lh_global (lh_name f) (MAP (lh_leval r) levels)) [])
    ==> lh_role_mask k v public a`;
  lh_check "LH_NUMERIC_ROW" LH_NUMERIC_ROW
    `!k:num->A->bool u w y l bound old e m r cap n v vs peers rows i z j
     p g d levels qs xs js b a carrier.
    let public = lh_record_run [] l and view = EL i vs in
    let f = lh_owner view and c = lh_row_ctor vs z in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\
    lh_program lh_catalog bound [] l /\ lh_includes old public /\
    lh_register old /\ lh_indexed old /\ lh_static old e /\
    lh_agrees (lh_vocab old) u w /\ lh_ctor_data k y old /\ lh_ctor_data k u public /\
    MEM (lh_group n v vs peers rows) old /\ lh_row_at vs i z j /\
    LENGTH qs = LENGTH (lh_pars f) /\ LENGTH js = LENGTH (lh_indices (lh_spec view)) /\
    lh_prefix e m r cap p g (lh_cname c) levels (APPEND qs xs) b /\
    carrier = lh_call (lh_name f) levels (APPEND qs js) /\ lh_has p g a carrier /\
    lh_numeric_owner public (lh_name f)
    ==> lh_role_mask k u public (lh_eval k w r d a) /\
        LENGTH (lh_ctors (lh_spec view)) = 2`;
  lh_check "LH_STRUCTURE_TAG" LH_STRUCTURE_TAG
    `!e a c. lh_register e /\ lh_nominal e a /\ LENGTH (lh_ctors (lh_spec a)) = 1 /\
    c = HD (lh_ctors (lh_spec a))
    ==> lh_projection_tag e (lh_name (lh_owner a)) = lh_cname c`;
  lh_check "LH_STRUCTURE_VALUES" LH_STRUCTURE_VALUES
    `!k:num->A->bool u w r d old f a xs i.
    let E = lh_eval k w r d in
    lh_agrees (lh_vocab old) u w /\ lh_listed old f /\
    xs = list_of_seq (\j. lh_proj_tm (lh_name f) j a) i
    ==> lh_project_values u (lh_name f) (LENGTH xs) (E a) = MAP E xs`;
  lh_check "LH_STRUCTURE_MODE_INCLUDES" LH_STRUCTURE_MODE_INCLUDES
    `!old public e vs i ns.
    lh_static old e /\ lh_includes old public /\ lh_structure_mode e vs i ns
    ==> lh_structure_mode public vs i ns`;
  lh_check "LH_ROW_MODES_AT" LH_ROW_MODES_AT
    `!k:num->A->bool u public old w e m r cap p g d vs i z j us a view c levels qs xs a' carrier.
    let E = lh_eval k w r d and f = lh_name (lh_owner view) in
    let N = lh_role_mask k u public in
    oc_sizes k /\ lh_register e /\ lh_register public /\ lh_nominal e view /\
    lh_nominal public view /\ lh_nominal old view /\ lh_agrees (lh_vocab old) u w /\
    lh_static old e /\ lh_includes old public /\ lh_ctor_data k u public /\
    lh_row_at vs i z j /\ view = EL i vs /\ c = lh_row_ctor vs z /\
    ALL2 lh_lequiv levels (MAP (lh_lsub (lh_actuals us)) (lh_levels view)) /\
    LENGTH xs = LENGTH (lh_fields c) /\
    lh_major_mode e m r cap p g vs view c (lh_row_shapes vs z) levels qs xs a a' carrier /\
    (0 < lh_dispatch_height (MAP (lh_leval r) us) view ==> lh_public_node k (E a') f j (MAP E xs)) /\
    (N (E a') ==> lh_numeric_owner public f /\ ALL N (MAP E xs) /\ lh_public_node k (E a') f j (MAP E xs)) /\
    (lh_numeric_owner public f ==> N (E a') /\ LENGTH (lh_ctors (lh_spec view)) = 2)
    ==> lh_row_modes k u public w e m r cap p g d vs i z j us a view c levels qs xs a' carrier`;
  lh_check "LH_DISPATCH_MASK" LH_DISPATCH_MASK
    `!k:num->A->bool raw next bound l a h f j xs.
    let public = lh_record_run [] l and handler = lh_with_roots k next in
    let N = lh_role_mask k (lh_prefix_table k raw handler l) public in
    lh_prefix_ready k raw handler bound l /\
    (if h = 0 then a = lh_star k else lh_public_node k a f j xs)
    ==> (0 < h ==> lh_public_node k a f j xs) /\
        (N a ==> lh_numeric_owner public f /\ ALL N xs /\ lh_public_node k a f j xs)`;
  lh_check "LH_MEMBER_VIEW" LH_MEMBER_VIEW
    `!e n v vs peers rows i view.
    lh_register e /\ MEM (lh_group n v vs peers rows) e /\ i < LENGTH vs /\ view = EL i vs
    ==> lh_nominal e view`;
  lh_check "LH_HISTORY_DISPATCH" LH_HISTORY_DISPATCH
    `!k:num->A->bool raw next bound earlier later w e m r cap g d p x y t n v vs peers rows
    i z j us ps ls js a view c subst levels qs xs a' carrier ra ca b out.
    let l = APPEND earlier later and handler = lh_with_roots k next in
    let public = lh_record_run [] l and u = lh_prefix_table k raw handler l in
    lh_dispatch_tables k raw next bound earlier later w e /\ lh_fits k w r g d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\
    lh_site e m r cap p g x y t n v vs peers rows i z j us ps ls js a view c
      subst levels qs xs a' carrier ra ca b out
    ==> lh_row_modes k u public w e m r cap p g d vs i z j us a view c levels qs xs a' carrier`;;
