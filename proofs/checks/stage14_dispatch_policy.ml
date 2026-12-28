(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PUBLIC_NODE; LH_NODE_CONTENTS; LH_ORDINAL_ROW;
     LH_NODE_ROW; LH_NODE_FIELDS; LH_DISPATCH_HEIGHT;
     LH_STRUCTURE_MODE; LH_PROJECT_VALUES; LH_NUMERIC_OWNER;
     LH_PUBLIC_POLICY; LH_BASE_SHAPE; LH_PUBLIC_NODE_UNIQUE;
     LH_NODE_CONTENTS_AT; LH_CARRIER_NODE; LH_PUBLIC_NODE_PROJECT;
     LH_HISTORY_MASK_OWNER; LH_ORDINAL_AT; LH_NODE_ROW_AT;
     LH_DISPATCH_HEIGHT_AT; LH_SOLE_ROW; LH_STRUCTURE_MODE_AT;
     LH_K_MODE_AT; LH_NOMINAL_SINGLE; LH_MAJOR_MODE_AT;
     LH_PROJECT_EXPLICIT; LH_PROJECT_REBUILT; LH_PROJECT_RECORDS;
     LH_POLICY_AT; LH_BASE_SHAPE_TX; LH_BASE_SHAPE_PROGRAM;
     LH_BASE_CASES; LH_BASE_FIELDS; LH_BASE_NODE;
     LH_HISTORY_BASE_SHAPE; LH_MASKED_NODE; LH_MASKED_FIELDS;
     LH_NUMERIC_VIEW] in
  if List.length results <> 37 || List.length (List.sort_uniq compare results) <> 37
  then failwith "stage 14 dispatch_policy inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 dispatch_policy result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PUBLIC_NODE_UNIQUE" LH_PUBLIC_NODE_UNIQUE
    `!k:num->A->bool z f j xs g i ys.
    oc_sizes k /\ lh_public_node k z f j xs /\ lh_public_node k z g i ys
    ==> f = g /\ j = i /\ xs = ys`;
  lh_check "LH_NODE_CONTENTS_AT" LH_NODE_CONTENTS_AT
    `!k:num->A->bool z f j xs. oc_sizes k /\ lh_public_node k z f j xs ==>
    lh_node_contents k f z = (j,xs)`;
  lh_check "LH_CARRIER_NODE" LH_CARRIER_NODE
    `!k:num->A->bool f us m h p s x.
    lh_ind_carrier k (lh_family k f us m h) p s /\ x IN lh_elts k s ==>
    ?j xs. lh_public_node k x f j xs`;
  lh_check "LH_PUBLIC_NODE_PROJECT" LH_PUBLIC_NODE_PROJECT
    `!k:num->A->bool z f j xs i.
    oc_sizes k /\ lh_public_node k z f j xs ==>
    ~(z = lh_star k) /\ lh_select_field k i z = EL i xs`;
  lh_check "LH_HISTORY_MASK_OWNER" LH_HISTORY_MASK_OWNER
    `!k:num->A->bool raw next cap l z f j xs.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler cap l /\ lh_role_mask k w e z /\ lh_public_node k z f j xs
    ==> (lh_present e lh_nat_roles /\ f = lh_id_of e lh_r_nat) \/
        (lh_present e lh_bool_roles /\ f = lh_id_of e lh_r_bool)`;
  lh_check "LH_ORDINAL_AT" LH_ORDINAL_AT
    `!n vs peers i j z. lh_row_at vs i z j ==>
   lh_ordinal_row n vs peers i j = lh_row_body (lh_formals n) vs peers z`;
  lh_check "LH_NODE_ROW_AT" LH_NODE_ROW_AT
    `!k:num->A->bool f n vs peers i a j xs z.
    oc_sizes k /\ lh_row_at vs i z j /\ lh_public_node k a f j xs ==>
    lh_node_fields k f a = xs /\
    lh_node_row k f n vs peers i a = lh_row_body (lh_formals n) vs peers z`;
  lh_check "LH_DISPATCH_HEIGHT_AT" LH_DISPATCH_HEIGHT_AT
    `!r us levels a.
    ALL2 lh_lequiv levels (MAP (lh_lsub (lh_actuals us)) (lh_levels a))
    ==> lh_dispatch_height (MAP (lh_leval r) us) a =
        lh_leval r (lh_lsub (lh_actuals levels) (lh_height (lh_owner a)))`;
  lh_check "LH_SOLE_ROW" LH_SOLE_ROW
    `!vs i z j. lh_row_at vs i z j /\ LENGTH (lh_ctors (lh_spec (EL i vs))) = 1 ==>
    j = 0 /\ lh_row_ctor vs z = HD (lh_ctors (lh_spec (EL i vs)))`;
  lh_check "LH_STRUCTURE_MODE_AT" LH_STRUCTURE_MODE_AT
    `!e vs i z j r us levels.
    lh_row_at vs i z j /\
    ALL2 lh_lequiv levels (MAP (lh_lsub (lh_actuals us)) (lh_levels (EL i vs))) ==>
    (lh_structure_mode e vs i (MAP (lh_leval r) us) <=>
       LENGTH (lh_ctors (lh_spec (EL i vs))) = 1 /\
       lh_indices (lh_owner (EL i vs)) = [] /\
       0 < lh_leval r (lh_lsub (lh_actuals levels) (lh_height (lh_owner (EL i vs)))) /\
       (?m fs nr. MEM (lh_block m fs nr) e /\ MEM (lh_name (lh_owner (EL i vs))) nr) /\
       ALL (\sh. sh = lh_plain) (lh_row_shapes vs z))`;
  lh_check "LH_K_MODE_AT" LH_K_MODE_AT
    `!vs i z j. lh_row_at vs i z j ==>
    ((?c. lh_k_guard vs (EL i vs) c) <=> lh_k_guard vs (EL i vs) (lh_row_ctor vs z))`;
  lh_check "LH_NOMINAL_SINGLE" LH_NOMINAL_SINGLE
    `!e a m r cap levels f c.
    lh_register e /\ lh_nominal e a /\
    lh_single e m r cap (lh_name (lh_owner a)) levels f c ==>
    f = lh_owner a /\ LENGTH (lh_ctors (lh_spec a)) = 1`;
  lh_check "LH_MAJOR_MODE_AT" LH_MAJOR_MODE_AT
    `!e vs i z j m r cap p g us levels qs xs a b carrier.
    let v = EL i vs in
    lh_register e /\ lh_nominal e v /\ lh_row_at vs i z j /\
    ALL2 lh_lequiv levels (MAP (lh_lsub (lh_actuals us)) (lh_levels v)) /\
    lh_major_mode e m r cap p g vs v (lh_row_ctor vs z)
       (lh_row_shapes vs z) levels qs xs a b carrier
    ==> a = b \/ (?c. lh_k_guard vs v c) \/
        lh_structure_mode e vs i (MAP (lh_leval r) us)`;
  lh_check "LH_PROJECT_EXPLICIT" LH_PROJECT_EXPLICIT
    `!k:num->A->bool w f j xs a.
    oc_sizes k /\ lh_public_node k a f j xs /\
    (!i z. w (lh_projection f i) [z] = lh_select_field k i z)
    ==> lh_project_values w f (LENGTH xs) a = xs`;
  lh_check "LH_PROJECT_REBUILT" LH_PROJECT_REBUILT
    `!k:num->A->bool w r d f n a.
    let E = lh_eval k w r d in
    lh_project_values w f n (E a) = MAP E (list_of_seq (\i. lh_proj_tm f i a) n)`;
  lh_check "LH_PROJECT_RECORDS" LH_PROJECT_RECORDS
    `!k:num->A->bool w r N J G d h f n a.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    lh_direct_records N T (J f) (lh_project_values w f n (E a)) (R a) =
    lh_vector_notes R (list_of_seq (\i. lh_proj_tm f i a) n)`;
  lh_check "LH_POLICY_AT" LH_POLICY_AT
    `!k:num->A->bool w e J n v vs peers i ns z j.
    let a = EL i vs and c = lh_row_ctor vs z in
    let f = lh_name (lh_owner a) and t = lh_row_body (lh_formals n) vs peers z in
    lh_row_at vs i z j ==>
    lh_public_policy k w e J n v vs peers i ns =
    (if lh_k_guard vs a c then (T,F,0,(\x:A. []),(\x:A. t))
     else if lh_structure_mode e vs i ns then
       (T,T,J f,lh_project_values w f (LENGTH (lh_fields c)),(\x:A. t))
     else if lh_numeric_owner e f then
       (T,F,0,lh_node_fields k f,lh_node_row k f n vs peers i)
     else (F,F,0,(\x:A. []),(\x:A. lh_ordinal_row n vs peers i 0)))`;
  lh_check "LH_BASE_SHAPE_TX" LH_BASE_SHAPE_TX
    `!tx e r cap items op c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof op c) items /\ (op = lh_r_nat \/ op = lh_r_bool)
    ==> lh_base_shape e c`;
  lh_check "LH_BASE_SHAPE_PROGRAM" LH_BASE_SHAPE_PROGRAM
    `!l cap e. lh_program lh_catalog cap e l /\
    (!op c. MEM (lh_roleof op c) e /\ (op = lh_r_nat \/ op = lh_r_bool)
       ==> lh_base_shape e c)
    ==> !op c. MEM (lh_roleof op c) (lh_record_run e l) /\
               (op = lh_r_nat \/ op = lh_r_bool)
            ==> lh_base_shape (lh_record_run e l) c`;
  lh_check "LH_BASE_CASES" LH_BASE_CASES
    `!k:num->A->bool raw next cap l c cs nr.
    let handler = lh_with_roots k next in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler cap l /\
    MEM (lh_block 0 [lh_fam c [] [] (lh_succ lh_zero) cs] nr) (lh_record_run [] l)
    ==> ?b t. lh_local_laws k 1 (lh_family k c [] 0 1) [] []
      (lh_ctor_meanings k w b (\j. lh_star k) (lh_fam c [] [] (lh_succ lh_zero) cs))
      (w (lh_global c []) []) t`;
  lh_check "LH_BASE_FIELDS" LH_BASE_FIELDS
    `!k:num->A->bool w b c t ys.
    (lh_fields t = [] \/ lh_fields t = [lh_assume (lh_const_tm c [])]) /\
    SND (lh_ctor_meaning k w b (\j. lh_star k) t) [] ys
    ==> ALL (\y. y IN lh_el k (w (lh_global c []) [])) ys`;
  lh_check "LH_BASE_NODE" LH_BASE_NODE
    `!k:num->A->bool w b c cs t z.
    let value = w (lh_global c []) [] in
    oc_sizes k /\
    lh_local_laws k 1 (lh_family k c [] 0 1) [] []
      (lh_ctor_meanings k w b (\j. lh_star k) (lh_fam c [] [] (lh_succ lh_zero) cs))
      value t /\
    ALL (\a. lh_fields a = [] \/ lh_fields a = [lh_assume (lh_const_tm c [])]) cs /\
    z IN lh_el k value ==>
    ?i ys. lh_public_node k z c i ys /\ ALL (\y. y IN lh_el k value) ys`;
  lh_check "LH_HISTORY_BASE_SHAPE" LH_HISTORY_BASE_SHAPE
    `!l cap c. lh_program lh_catalog cap [] l /\ lh_numeric_owner (lh_record_run [] l) c
    ==> lh_base_shape (lh_record_run [] l) c`;
  lh_check "LH_MASKED_NODE" LH_MASKED_NODE
    `!k:num->A->bool raw next cap l z.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler cap l /\ lh_role_mask k w e z ==>
    ?c i ys. lh_public_node k z c i ys /\ ALL (lh_role_mask k w e) ys`;
  lh_check "LH_MASKED_FIELDS" LH_MASKED_FIELDS
    `!k:num->A->bool raw next cap l z c i xs.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let N = lh_role_mask k (lh_prefix_table k raw handler l) e in
    lh_prefix_ready k raw handler cap l /\ N z /\ lh_public_node k z c i xs ==> ALL N xs`;
  lh_check "LH_NUMERIC_VIEW" LH_NUMERIC_VIEW
    `!l cap a.
    let e = lh_record_run [] l in
    lh_program lh_catalog cap [] l /\ lh_nominal e a /\
    lh_numeric_owner e (lh_name (lh_owner a)) ==>
    LENGTH (lh_ctors (lh_spec a)) = 2 /\ lh_pars (lh_owner a) = [] /\
    lh_indices (lh_owner a) = []`;;
