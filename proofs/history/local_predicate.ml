(* A local predicate law uses constructor numbers in the owner's list.
   Keep the generated presentation separately for simultaneous induction. *)
let LH_LOCAL_PREDICATE = new_definition
 `lh_local_predicate (k:num->A->bool) js
    (ms:((num->A)#(A list->A list->bool))list) code <=>
    code = lh_prp k (?j ys. j < LENGTH ms /\ SND (EL j ms) js ys)`;;
