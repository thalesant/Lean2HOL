(* A total sequence supplies the local values. Only the in-scope
   indices matter. The type returned by lh_local already includes
   weakening over the entry itself and all newer entries. *)
let LH_ENTRY_SAT = new_recursive_definition LH_ENTRY_RECURSION
 `(!k:num->A->bool w r d x a. lh_entry_sat k w r d x (lh_assume a) <=>
       x IN lh_el k (lh_eval k w r d a)) /\
  (!k w r d x a v. lh_entry_sat k w r d x (lh_define a v) <=>
       x IN lh_el k (lh_eval k w r d a) /\ x = lh_eval k w r d v)`;;

let LH_FITS = new_definition
 `lh_fits (k:num->A->bool) w r g d <=>
    !i e. lh_local g i e ==> lh_entry_sat k w r d (d i) e`;;

let LH_FITS_EMPTY = prove
 (`!k:num->A->bool w r d. lh_fits k w r [] d`,
  REWRITE_TAC[LH_FITS; LH_LOCAL; LENGTH; LT]);;

let LH_ENTRY_SHIFT = prove
 (`!e k:num->A->bool w r d x y.
    lh_entry_sat k w r (lh_push x d) y (lh_emap (lh_weaken 1) e) <=>
    lh_entry_sat k w r d y e`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN
  REWRITE_TAC[LH_ENTRY_SAT; LH_EMAP; LH_EVAL_WEAKEN]);;

let LH_FORALL_INDEX = prove
 (`!p:num->bool. (!i. p i) <=> p 0 /\ (!i. p (SUC i))`,
  MESON_TAC[num_CASES]);;

let LH_FITS_SNOC = prove
 (`!k:num->A->bool w r g e d x.
    lh_fits k w r (APPEND g [e]) (lh_push x d) <=>
    lh_fits k w r g d /\ lh_entry_sat k w r d x e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_FITS] THEN
  GEN_REWRITE_TAC LAND_CONV [LH_FORALL_INDEX] THEN
  REWRITE_TAC[LH_LOCAL_LAST; LH_LOCAL_PREV; LH_PUSH] THEN
  MESON_TAC[LH_ENTRY_SHIFT]);;

let LH_FITS_EXT = prove
 (`!k:num->A->bool w r g a d x.
    lh_fits k w r (lh_ext g a) (lh_push x d) <=>
    lh_fits k w r g d /\ x IN lh_el k (lh_eval k w r d a)`,
  REWRITE_TAC[LH_EXT; LH_FITS_SNOC; LH_ENTRY_SAT]);;

let LH_FITS_DEF = prove
 (`!k:num->A->bool w r g a v d x.
    lh_fits k w r (APPEND g [lh_define a v]) (lh_push x d) <=>
    lh_fits k w r g d /\ x IN lh_el k (lh_eval k w r d a) /\ x = lh_eval k w r d v`,
  REWRITE_TAC[LH_FITS_SNOC; LH_ENTRY_SAT]);;

let LH_SUB_FITS = new_definition
 `lh_sub_fits (k:num->A->bool) w r d s g <=>
    !i e. lh_local g i e ==>
          lh_entry_sat k w r d (lh_eval k w r d (s i)) (lh_emap (lh_sub s) e)`;;

let LH_EVAL_ENTRY_SUB = prove
 (`!e k:num->A->bool w r d s x.
    lh_entry_sat k w r d x (lh_emap (lh_sub s) e) <=>
    lh_entry_sat k w r (lh_eval k w r d o s) x e`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN
  REWRITE_TAC[LH_ENTRY_SAT; LH_EMAP; LH_EVAL_SUB]);;

let LH_FITS_SUB = prove
 (`!k:num->A->bool w r d s g. lh_sub_fits k w r d s g <=>
      lh_fits k w r g (lh_eval k w r d o s)`,
  REWRITE_TAC[LH_SUB_FITS; LH_FITS; LH_EVAL_ENTRY_SUB; o_THM]);;

let LH_SAT = new_definition
 `lh_sat (k:num->A->bool) w r d x y a <=>
    lh_eval k w r d x = lh_eval k w r d y /\
    lh_eval k w r d x IN lh_el k (lh_eval k w r d a)`;;

let LH_HOLDS = new_definition
 `lh_holds (k:num->A->bool) w r g x y a <=>
    !d. lh_fits k w r g d ==> lh_sat k w r d x y a`;;

let LH_HOLDS_SUB = prove
 (`!k:num->A->bool w r g x y a d s.
     lh_holds k w r g x y a /\ lh_sub_fits k w r d s g ==>
     lh_sat k w r d (lh_sub s x) (lh_sub s y) (lh_sub s a)`,
  REWRITE_TAC[LH_HOLDS; LH_SAT; LH_FITS_SUB; LH_EVAL_SUB] THEN MESON_TAC[]);;
