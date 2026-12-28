(* Observer requirements in the temporary signature. There is no
   assumption about which child is exposed, or its resulting indices. *)
let LH_MARKED_SCOPE = new_definition
 `lh_marked_scope (k:num->A->bool) w e m r cap fs (ps:lh_entry list) N J G label <=>
    (!i. i < LENGTH fs ==>
       let key = lh_global (lh_name (EL i fs)) (list_of_seq r m) in
       G key = lh_header_mark k N (label i) (w key []) (LENGTH (lh_indices (EL i fs))) (LENGTH ps)) /\
    (!g d. lh_binders g /\ lh_fits k w r g d ==>
       lh_watch k w e m r cap g N J G d (\j. {}) /\
       (!x a b u. lh_path (lh_derives e m r cap) g x (lh_pi_tm a b) (lh_sort_tm u)
                   ==> ~N (lh_eval k w r d (lh_pi_tm a b))) /\
       (!i xs. i < LENGTH fs /\
          lh_prefix e m r cap (lh_derives e m r cap) g (lh_name (EL i fs)) (lh_formals m)
            xs (lh_sort_tm (lh_height (EL i fs)))
          ==> lh_clear N (lh_eval k w r d) (lh_const_tm (lh_name (EL i fs)) (lh_formals m)) xs))`;;

let LH_INPUT_ROUTE = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d ts b.
      lh_input_route k v d [] ts b =
       (\xs:A list cs:A list j:num js. xs = [] /\ cs = [] /\ j = b /\ js = MAP (v d) ts)) /\
  (!k v d a ds ts b. lh_input_route k v d (CONS a ds) ts b =
    (\xs cs j js. ?x ys es. xs = CONS x ys /\ cs = CONS (v d a) es /\
       x IN lh_el k (v d a) /\ lh_input_route k v (lh_push x d) ds ts b ys es j js))`;;

(* Only the selected header needs the marker and clearance laws. *)
let LH_SELECTED_SCOPE = new_definition
 `lh_selected_scope (k:num->A->bool) w e m r cap fs (ps:lh_entry list) N J G label target <=>
    (!i. i = target /\ i < LENGTH fs ==>
       let key = lh_global (lh_name (EL i fs)) (list_of_seq r m) in
       G key = lh_header_mark k N (label i) (w key []) (LENGTH (lh_indices (EL i fs))) (LENGTH ps)) /\
    (!g d. lh_binders g /\ lh_fits k w r g d ==>
       lh_watch k w e m r cap g N J G d (\j. {}) /\
       (!x a b u. lh_path (lh_derives e m r cap) g x (lh_pi_tm a b) (lh_sort_tm u)
                   ==> ~N (lh_eval k w r d (lh_pi_tm a b))) /\
       (!i xs. i = target /\ i < LENGTH fs /\
          lh_prefix e m r cap (lh_derives e m r cap) g (lh_name (EL i fs)) (lh_formals m)
            xs (lh_sort_tm (lh_height (EL i fs)))
          ==> lh_clear N (lh_eval k w r d) (lh_const_tm (lh_name (EL i fs)) (lh_formals m)) xs))`;;

let LH_ALL_SELECTED = prove
 (`!k:num->A->bool w e m r cap fs ps N J G label i.
    lh_marked_scope k w e m r cap fs ps N J G label
    ==> lh_selected_scope k w e m r cap fs ps N J G label i`,
  REWRITE_TAC[LH_MARKED_SCOPE; LH_SELECTED_SCOPE] THEN MESON_TAC[]);;
