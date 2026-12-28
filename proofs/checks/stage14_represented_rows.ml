(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_SOURCE_VIEW; LH_INSTALLED_NODES; LH_SOURCE_COPIES;
     LH_SOURCE_VIEWS; LH_SOURCE_DIMENSIONS; LH_SOURCE_GROUP_TX;
     LH_SOURCE_GROUP_RUN; LH_HISTORY_DIMENSIONS; LH_DIRECT_PUBLIC_NODE;
     LH_PRED_PUBLIC_STAR; LH_ARGUMENT_COUNT; LH_REGISTERED_VIEW;
     LH_INSTALLED_ROW; LH_SITE_NODE; LH_LISTED_CONSTRUCTOR;
     LH_PUBLIC_SUPPLIED; LH_TRANSPORT_NODES] in
  if List.length results <> 17 || List.length (List.sort_uniq compare results) <> 17
  then failwith "stage 14 represented_rows inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 represented_rows result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_SOURCE_COPIES" LH_SOURCE_COPIES
    `!key ps vs. lh_copy_view ps key vs ==> ALL lh_source_view vs`;
  lh_check "LH_SOURCE_VIEWS" LH_SOURCE_VIEWS
    `!e m r cap fs ps h keys hits wide vs.
   lh_expansion e m r cap fs ps h keys hits wide vs ==> ALL lh_source_view vs`;
  lh_check "LH_SOURCE_DIMENSIONS" LH_SOURCE_DIMENSIONS
    `!a. lh_source_view a ==>
   LENGTH (lh_indices (lh_spec a)) = LENGTH (lh_indices (lh_owner a)) /\
   LENGTH (lh_ctors (lh_spec a)) = LENGTH (lh_ctors (lh_owner a)) /\
   !j. j < LENGTH (lh_ctors (lh_spec a)) ==>
     lh_cname (EL j (lh_ctors (lh_spec a))) = lh_cname (EL j (lh_ctors (lh_owner a))) /\
     LENGTH (lh_fields (EL j (lh_ctors (lh_spec a)))) =
       LENGTH (lh_fields (EL j (lh_ctors (lh_owner a))))`;
  lh_check "LH_SOURCE_GROUP_TX" LH_SOURCE_GROUP_TX
    `!tx e s cap items n v vs peers rows.
    lh_transaction lh_catalog e s cap tx (APPEND e items) /\
    MEM (lh_group n v vs peers rows) items ==> ALL lh_source_view vs`;
  lh_check "LH_SOURCE_GROUP_RUN" LH_SOURCE_GROUP_RUN
    `!l cap e n v vs peers rows.
    lh_program lh_catalog cap e l /\ MEM (lh_group n v vs peers rows) (lh_record_run e l)
    ==> MEM (lh_group n v vs peers rows) e \/ ALL lh_source_view vs`;
  lh_check "LH_HISTORY_DIMENSIONS" LH_HISTORY_DIMENSIONS
    `!l cap n v vs peers rows i z j.
    lh_program lh_catalog cap [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ lh_row_at vs i z j
    ==> let a = EL i vs in
        let ts = lh_ctors (lh_owner a) in
        j < LENGTH ts /\
        LENGTH (lh_indices (lh_spec a)) = LENGTH (lh_indices (lh_owner a)) /\
        lh_cname (lh_row_ctor vs z) = lh_cname (EL j ts) /\
        LENGTH (lh_fields (lh_row_ctor vs z)) = LENGTH (lh_fields (EL j ts))`;
  lh_check "LH_DIRECT_PUBLIC_NODE" LH_DIRECT_PUBLIC_NODE
    `!k:num->A->bool h v d r vs tab cs rows result s f i z j js a xs.
    let b = lh_original_label k h r vs in
    let sys = lh_direct_rules k h v d b tab cs rows (lh_row_index vs) result (lh_row_tag vs) in
    lh_direct_ready k h v d b tab cs rows /\ lh_applicable sys (s,f) /\
    lh_row_at vs i z j /\ lh_row_number k s = z /\
    lh_out sys (s,f) = ((i,js),a) /\ lh_stored k v d rows s f F = xs
    ==> lh_public_node k a (lh_name (lh_owner (EL i vs))) j xs`;
  lh_check "LH_PRED_PUBLIC_STAR" LH_PRED_PUBLIC_STAR
    `!k:num->A->bool v d cs rows owner result s f i js a.
    lh_out (lh_pred_rules k v d cs rows owner result) (s,f) = ((i,js),a)
    ==> a = lh_star k`;
  lh_check "LH_ARGUMENT_COUNT" LH_ARGUMENT_COUNT
    `!es p g acc xs ys. lh_arg_eq p g acc es xs ys ==> LENGTH xs = LENGTH es`;
  lh_check "LH_REGISTERED_VIEW" LH_REGISTERED_VIEW
    `!l cap n v vs peers rows i.
    lh_program lh_catalog cap [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ i < LENGTH vs
    ==> lh_nominal (lh_record_run [] l) (EL i vs)`;
  lh_check "LH_INSTALLED_ROW" LH_INSTALLED_ROW
    `!k:num->A->bool w l bound e m r cap n v vs peers rows i z j us qs xs d b.
    let E = lh_eval k w r d and f = lh_owner (EL i vs) and c = lh_row_ctor vs z in
    let a = E (lh_call (lh_cname c) us (APPEND qs xs)) in
    lh_program lh_catalog bound [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ lh_row_at vs i z j /\
    lh_installed_nodes k w (lh_record_run [] l) e m r cap /\
    LENGTH qs = LENGTH (lh_pars f) /\ LENGTH xs = LENGTH (lh_fields c) /\
    lh_supplied_prefix k w e m r cap d (lh_cname c) us (APPEND qs xs) b
    ==> if lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) = 0
        then a = lh_star k
        else lh_public_node k a (lh_name f) j (MAP E xs)`;
  lh_check "LH_SITE_NODE" LH_SITE_NODE
    `!k:num->A->bool w e m r cap g d p l bound x y t n v vs peers rows
    i z j us ps ls js a view c subst levels qs xs a' carrier ra ca b out.
    let E = lh_eval k w r d in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!z. p z ==> lh_derives e m r cap z) /\
    lh_program lh_catalog bound [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\
    lh_installed_nodes k w (lh_record_run [] l) e m r cap /\
    lh_site e m r cap p g x y t n v vs peers rows i z j us ps ls js a view c
      subst levels qs xs a' carrier ra ca b out
    ==> if lh_dispatch_height (MAP (lh_leval r) us) view = 0
        then E a' = lh_star k
        else lh_public_node k (E a') (lh_name (lh_owner view)) j (MAP E xs)`;
  lh_check "LH_LISTED_CONSTRUCTOR" LH_LISTED_CONSTRUCTOR
    `!e f j. lh_indexed e /\ lh_listed e f /\ j < LENGTH (lh_ctors f)
    ==> lh_named e (lh_cname (EL j (lh_ctors f)))`;
  lh_check "LH_PUBLIC_SUPPLIED" LH_PUBLIC_SUPPLIED
    `!k:num->A->bool w public e m r cap d c us args b.
    (lh_static public e \/ (lh_same_keys public e /\ ~MEM lh_templates e)) /\
    lh_named public c /\ lh_supplied_prefix k w e m r cap d c us args b
    ==> lh_supplied_prefix k w public m r cap d c us args b`;
  lh_check "LH_TRANSPORT_NODES" LH_TRANSPORT_NODES
    `!k:num->A->bool w public e m r cap.
    lh_indexed public /\
    (lh_static public e \/ (lh_same_keys public e /\ ~MEM lh_templates e)) /\
    lh_installed_nodes k w public public m r cap
    ==> lh_installed_nodes k w public e m r cap`;;
