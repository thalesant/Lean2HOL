(* Full assignment just before field n. A recursive field still extends
   the written context even though the compact assignment skips it. *)
let LH_BEFORE_FIELD = new_recursive_definition num_RECURSION
 `(!d:num->A ys:A list. lh_before_field d ys 0 = d) /\
  (!d ys n. lh_before_field d ys (SUC n) =
            lh_before_field (lh_push (HD ys) d) (TL ys) n)`;;

let LH_SKIP_CHILD = prove
 (`!x:A d u:num->num. lh_push x d o (SUC o u) = d o u`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; LH_PUSH]);;
