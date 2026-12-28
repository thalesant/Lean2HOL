(* Global support is distinct from free local variables. At a constant
   it includes the resolved tuple of numerical universe arguments. *)
let LH_AGREES = new_definition
 `lh_agrees s (w:lh_symbol->A list->A) v <=> !z. z IN s ==> w z = v z`;;

let LH_AGREES_REFL = prove
 (`!s w:lh_symbol->A list->A. lh_agrees s w w`,
  REWRITE_TAC[LH_AGREES]);;

let LH_AGREES_TRANS = prove
 (`!s w:lh_symbol->A list->A v u.
     lh_agrees s w v /\ lh_agrees s v u ==> lh_agrees s w u`,
  REWRITE_TAC[LH_AGREES] THEN MESON_TAC[]);;

let LH_READS = new_recursive_definition LH_TERM_RECURSION
 `(!s r i. lh_reads s r (lh_var i) <=> T) /\
  (!s r u. lh_reads s r (lh_sort_tm u) <=> T) /\
  (!s r c us. lh_reads s r (lh_const_tm c us) <=>
     lh_global c (MAP (lh_leval r) us) IN s) /\
  (!s r f x. lh_reads s r (lh_apply f x) <=> lh_reads s r f /\ lh_reads s r x) /\
  (!s r a b. lh_reads s r (lh_lam_tm a b) <=> lh_reads s r a /\ lh_reads s r b) /\
  (!s r a b. lh_reads s r (lh_pi_tm a b) <=> lh_reads s r a /\ lh_reads s r b) /\
  (!s r a v b. lh_reads s r (lh_let a v b) <=>
     lh_reads s r a /\ lh_reads s r v /\ lh_reads s r b) /\
  (!s r f i x. lh_reads s r (lh_proj_tm f i x) <=>
     lh_projection f i IN s /\ lh_reads s r x) /\
  (!s r n. lh_reads s r (lh_numeral n) <=> lh_number n IN s) /\
  (!s r bs. lh_reads s r (lh_string bs) <=> lh_bytes bs IN s)`;;

let LH_EVAL_AGREE = prove
 (`!t s k:num->A->bool w v r.
    lh_agrees s w v /\ lh_reads s r t
    ==> !d. lh_eval k w r d t = lh_eval k v r d t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a. lh_reads s r a ==> !d.
    lh_eval (k:num->A->bool) w r d a = lh_eval k v r d a`
    (fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_READS; LH_EVAL] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_AGREES]) THEN
  DISCH_TAC THEN ASM_SIMP_TAC[]);;

let LH_ENTRY_READS = new_recursive_definition LH_ENTRY_RECURSION
 `(!s r a. lh_entry_reads s r (lh_assume a) <=> lh_reads s r a) /\
  (!s r a x. lh_entry_reads s r (lh_define a x) <=> lh_reads s r a /\ lh_reads s r x)`;;

let LH_TREADS = new_definition
 `lh_treads s r g <=> !i e. lh_local g i e ==> lh_entry_reads s r e`;;

let LH_ENTRY_AGREE = prove
 (`!e s k:num->A->bool w v r d x.
     lh_agrees s w v /\ lh_entry_reads s r e ==>
     (lh_entry_sat k w r d x e <=> lh_entry_sat k v r d x e)`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN
  REWRITE_TAC[LH_ENTRY_SAT; LH_ENTRY_READS] THEN MESON_TAC[LH_EVAL_AGREE]);;

let LH_FITS_AGREE = prove
 (`!s k:num->A->bool w v r g d. lh_agrees s w v /\ lh_treads s r g
    ==> (lh_fits k w r g d <=> lh_fits k v r g d)`,
  REWRITE_TAC[LH_TREADS; LH_FITS] THEN MESON_TAC[LH_ENTRY_AGREE]);;

let LH_HOLDS_AGREE = prove
 (`!s k:num->A->bool w v r g x y a.
    lh_agrees s w v /\ lh_treads s r g /\
    lh_reads s r x /\ lh_reads s r y /\ lh_reads s r a
    ==> (lh_holds k w r g x y a <=> lh_holds k v r g x y a)`,
  REWRITE_TAC[LH_HOLDS; LH_SAT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  ASM_MESON_TAC[LH_EVAL_AGREE; LH_FITS_AGREE]);;
