(* Shared numerical operation for the model and the source level algebra. *)
let LH_IMAX = new_definition
 `lh_imax i j = if j = 0 then 0 else MAX i j`;;
