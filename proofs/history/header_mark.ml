(* A header takes parameters first. Only the subsequent index values
   are recorded on the stop. The component number is a position. *)
let LH_HEADER_MARK = new_recursive_definition num_RECURSION
 `(!k:num->A->bool N b a n. lh_header_mark k N b a n 0 = lh_marker k N b [] a n) /\
  (!k N b a n m. lh_header_mark k N b a n (SUC m) =
     lh_mask N a (lh_tabulate N (:A)
       (\x s. lh_header_mark k N b (lh_app k a x) n m)))`;;
