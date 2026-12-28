(* The catalogue interface is total on numbers even outside the
   expansion. An empty set of public copy truths requires no ancestor. *)
let LH_NO_TRUE_COPIES = prove
 (`!k:num->A->bool sys c X. lh_copy_data k sys c X {}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_COPY_DATA] THEN
  MAP_EVERY EXISTS_TAC [`\i:num. {}:A list->bool`;`\t:lh_term. lh_star (k:num->A->bool)`;
    `\i:num. lh_call 0 [] [lh_var 0]`;`\i:num. 0`] THEN
  REWRITE_TAC[LH_CATALOGUE; LH_PRIOR_BLOCKS; NOT_IN_EMPTY] THEN
  REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`0`;`[]:lh_level list`;`lh_var 0`;
    `[]:lh_term list`] THEN REFL_TAC);;

let LH_EMPTY_PUBLIC = prove
 (`!k:num->A->bool sys c X P. P = {} ==> lh_copy_data k sys c X P`,
  SIMP_TAC[LH_NO_TRUE_COPIES]);;
