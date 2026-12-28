(* Keep the field list and the compact choice together. The truth set
   determines the value of each recursive input code. *)
let LH_PREDICATE_PRESENTATION = new_definition
 `lh_predicate_presentation (k:num->A->bool) v d cs rows owner result Z C <=>
   !j. j IN cs ==>
     (!q ys. C q j ys ==>
         lh_field_tuple k (rows j) ys IN lh_choices k v d (rows j) /\
         lh_match_given k (rows j) (lh_field_tuple k (rows j) ys) ys /\
         q = lh_index_at v (lh_extend_tuple k d (lh_field_tuple k (rows j) ys))
                         (owner j) (result j)) /\
     (!x ys. x IN lh_choices k v d (rows j) ==>
        (lh_actual_fields k v d (rows j) 0 x
          (\p. lh_prp k (lh_port_target k v d (rows j) 0 x p IN Z)) ys <=>
         lh_match_given k (rows j) x ys /\
         C (lh_index_at v (lh_extend_tuple k d x) (owner j) (result j)) j ys))`;;
