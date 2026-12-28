(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_LIST_MODEL; LH_LIST_EMBED; LH_HEADER_FIBRE;
     LH_ISSUED_FIBRE; LH_IDENTITY_FIBRE; LH_HISTORY_IDENTITY;
     LH_GRANTED_CTOR; LH_LIST_NIL_AT; LH_LIST_CONS_AT;
     LH_LIST_FIBRE; LH_LIST_MODEL_AT; LH_HISTORY_LIST;
     LH_LIST_EMBED_IN; LH_LIST_DISJOINT; LH_LIST_INJECTION;
     LH_LIST_EMBED_CLAUSES; LH_LIST_EMBED_INJECTIVE] in
  if List.length results <> 17 || List.length (List.sort_uniq compare results) <> 17
  then failwith "stage 14 designated_fibres inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 designated_fibres result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_HEADER_FIBRE" LH_HEADER_FIBRE
    `!k:num->A->bool w v y e m r cap fs ps h f j c qs ds is xs d js.
    lh_ctor_site k w v y e m r cap fs ps h f j c qs ds is /\
    lh_walk_fields k w r (\i. lh_star k) (lh_pars f) xs d /\
    lh_index_spine k (lh_eval k w r) d (lh_indices f) js
    ==> lh_restored_fibre k (lh_leval r (lh_height f)) (lh_name f) (list_of_seq r m) xs js
        (lh_ctor_meanings k v r d f)
        (lh_run_args k (y (lh_global (lh_name f) (list_of_seq r m)) []) (APPEND xs js))`;
  lh_check "LH_ISSUED_FIBRE" LH_ISSUED_FIBRE
    `!k:num->A->bool y e f j i.
    lh_ctor_data k y e /\ lh_listed e f /\ j < LENGTH (lh_ctors f) /\
    MEM (lh_checked (lh_cname (EL j (lh_ctors f))) [i]) e
    ==> ?w v r. oc_sizes k /\ r 0 = i /\
        v (lh_global (lh_name f) [i]) = y (lh_global (lh_name f) [i]) /\
        !xs d js. lh_walk_fields k w r (\p. lh_star k) (lh_pars f) xs d /\
          lh_index_spine k (lh_eval k w r) d (lh_indices f) js
          ==> lh_restored_fibre k (lh_leval r (lh_height f)) (lh_name f) [i] xs js
              (lh_ctor_meanings k v r d f)
              (lh_run_args k (y (lh_global (lh_name f) [i]) []) (APPEND xs js))`;
  lh_check "LH_IDENTITY_FIBRE" LH_IDENTITY_FIBRE
    `!k:num->A->bool y e c d i a x z.
    let f = lh_identity_family c d in
    let eqv = lh_run_args k (y (lh_global c [i]) []) [a;x;z] in
    lh_ctor_data k y e /\ lh_listed e f /\ MEM (lh_checked d [i]) e /\
    a IN lh_class k i /\ x IN lh_el k a /\ z IN lh_el k a
    ==> eqv = lh_prp k (x = z)`;
  lh_check "LH_HISTORY_IDENTITY" LH_HISTORY_IDENTITY
    `!k:num->A->bool y l limit i.
    let e = lh_record_run [] l in
    let eqv = y (lh_global (lh_id_of e lh_r_identity) [i]) [] in
    lh_program lh_catalog limit [] l /\ lh_ctor_data k y e /\
    lh_present e [lh_r_identity;lh_r_refl] /\
    MEM (lh_checked (lh_id_of e lh_r_identity) [i]) e
    ==> !a x z. a IN lh_class k i /\ x IN lh_el k a /\ z IN lh_el k a
        ==> lh_app k (lh_app k (lh_app k eqv a) x) z = lh_prp k (x = z)`;
  lh_check "LH_GRANTED_CTOR" LH_GRANTED_CTOR
    `!k:num->A->bool y e f j i c qs ds js.
    lh_ctor_data k y e /\ lh_listed e f /\ j < LENGTH (lh_ctors f) /\
    EL j (lh_ctors f) = lh_con c qs ds js /\ MEM (lh_checked c [i]) e
    ==> ?v r. oc_sizes k /\ r 0 = i /\
        v (lh_global (lh_name f) [i]) = y (lh_global (lh_name f) [i]) /\
        !xs u ys p. lh_walk_fields k v r (\m. lh_star k) qs xs u /\
          lh_walk_fields k v r u ds ys p ==>
          let a = lh_eval k v r p (lh_result_term 1 f ds js) in
          lh_run_args k (y (lh_global c [i]) []) (APPEND xs ys) =
            lh_make k (lh_leval r (lh_height f)) a j ys /\
          lh_make k (lh_leval r (lh_height f)) a j ys IN lh_el k a`;
  lh_check "LH_LIST_NIL_AT" LH_LIST_NIL_AT
    `!k:num->A->bool y e c d g i a.
    let f = lh_list_family c d g in
    let l = lh_app k (y (lh_global c [i]) []) a in
    let z = lh_app k (y (lh_global d [i]) []) a in
    lh_ctor_data k y e /\ lh_listed e f /\ MEM (lh_checked d [i]) e /\
    a IN lh_class k (SUC i)
    ==> z = lh_make k (SUC i) l 0 [] /\ z IN lh_el k l`;
  lh_check "LH_LIST_CONS_AT" LH_LIST_CONS_AT
    `!k:num->A->bool y e c d g i a x xs.
    let f = lh_list_family c d g in
    let l = lh_app k (y (lh_global c [i]) []) a in
    let z = lh_twice k (lh_app k (y (lh_global g [i]) []) a) x xs in
    lh_ctor_data k y e /\ lh_listed e f /\ MEM (lh_checked g [i]) e /\
    a IN lh_class k (SUC i) /\ x IN lh_el k a /\ xs IN lh_el k l
    ==> z = lh_make k (SUC i) l 1 [x;xs] /\ z IN lh_el k l`;
  lh_check "LH_LIST_FIBRE" LH_LIST_FIBRE
    `!k:num->A->bool y e c d g i a.
    let f = lh_list_family c d g in
    let l = lh_app k (y (lh_global c [i]) []) a in
    lh_ctor_data k y e /\ lh_listed e f /\ MEM (lh_checked d [i]) e /\
    a IN lh_class k (SUC i)
    ==> l IN lh_class k (SUC i) /\
        (!j ys. ALL (lh_valid k) ys ==> lh_public_node k (lh_make k (SUC i) l j ys) c j ys)`;
  lh_check "LH_LIST_MODEL_AT" LH_LIST_MODEL_AT
    `!k:num->A->bool y e c d g i a.
    let f = lh_list_family c d g in
    lh_ctor_data k y e /\ lh_listed e f /\ MEM (lh_checked d [i]) e /\
    MEM (lh_checked g [i]) e /\ a IN lh_class k (SUC i)
    ==> lh_list_model k i a c (lh_app k (y (lh_global c [i]) []) a)
          (lh_app k (y (lh_global d [i]) []) a) (lh_app k (y (lh_global g [i]) []) a)`;
  lh_check "LH_HISTORY_LIST" LH_HISTORY_LIST
    `!k:num->A->bool y l limit i a.
    let e = lh_record_run [] l in
    let at_level = \op. lh_app k (y (lh_global (lh_id_of e op) [i]) []) a in
    lh_program lh_catalog limit [] l /\ lh_ctor_data k y e /\
    lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
    MEM (lh_checked (lh_id_of e lh_r_list) [i]) e /\ a IN lh_class k (SUC i)
    ==> lh_list_model k i a (lh_id_of e lh_r_list)
          (at_level lh_r_list) (at_level lh_r_nil) (at_level lh_r_cons)`;
  lh_check "LH_LIST_EMBED_IN" LH_LIST_EMBED_IN
    `!xs k:num->A->bool i a c l z f.
    lh_list_model k i a c l z f /\ ALL (\x. x IN lh_el k a) xs
    ==> lh_list_embed k z f xs IN lh_el k l`;
  lh_check "LH_LIST_DISJOINT" LH_LIST_DISJOINT
    `!k:num->A->bool i a c l z f x xs.
    oc_sizes k /\ lh_list_model k i a c l z f /\ x IN lh_el k a /\ xs IN lh_el k l
    ==> ~(lh_twice k f x xs = z)`;
  lh_check "LH_LIST_INJECTION" LH_LIST_INJECTION
    `!k:num->A->bool i a c l z f x xs y ys.
    oc_sizes k /\ lh_list_model k i a c l z f /\
    x IN lh_el k a /\ xs IN lh_el k l /\ y IN lh_el k a /\ ys IN lh_el k l
    ==> (lh_twice k f x xs = lh_twice k f y ys <=> x = y /\ xs = ys)`;
  lh_check "LH_LIST_EMBED_CLAUSES" LH_LIST_EMBED_CLAUSES
    `(!k:num->A->bool z f. lh_list_embed k z f [] = z) /\
   (!k:num->A->bool z f h t. lh_list_embed k z f (CONS h t) =
        lh_twice k f h (lh_list_embed k z f t))`;
  lh_check "LH_LIST_EMBED_INJECTIVE" LH_LIST_EMBED_INJECTIVE
    `!xs ys k:num->A->bool i a c l z f.
    oc_sizes k /\ lh_list_model k i a c l z f /\
    ALL (\x. x IN lh_el k a) xs /\ ALL (\x. x IN lh_el k a) ys
    ==> (lh_list_embed k z f xs = lh_list_embed k z f ys <=> xs = ys)`;;
