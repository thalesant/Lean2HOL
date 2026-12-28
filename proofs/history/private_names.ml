(* The fresh name and the complete written origin of each private head.
   Keys, including their levels and fixed terms, are kept before evaluation. *)
let LH_PRIVATE_LIST = new_recursive_definition LH_KEY5_RECURSION
 `!q:lh_instance->num->num gs us qs.
    lh_sibling_list q (lh_nested gs us qs) =
      MAP (\f. (q (lh_nested gs us qs) (lh_name f),us,qs,f)) gs`;;

let LH_FRONT = new_definition
 `lh_front a = (lh_name a,lh_pars a,lh_indices a,lh_height a)`;;

let LH_PRIVATE_FRONT = new_definition
 `lh_private_front ps x =
    let a = lh_special ps (FST (SND x)) (FST (SND (SND x))) (SND (SND (SND x))) in
    (FST x:num,ps,lh_indices a,lh_height a)`;;

let LH_EXPAND_FRONT = prove
 (`!a e s p q ren b. lh_expand_fam e s p q ren a b ==>
    lh_front b = (ren (lh_name a),lh_pars a,lh_indices a,lh_height a)`,
  MATCH_MP_TAC LH_FAM_INDUCT THEN REWRITE_TAC[LH_EXPAND_FAM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_FRONT; LH_NAME; LH_PARS; LH_INDICES; LH_HEIGHT]);;
