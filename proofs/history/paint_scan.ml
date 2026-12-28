(* A decision is made at the application node where the scan first
   consumes its last fixed argument. U is the original expansion.
   A marks selected exact hits. C covers other exact replacements
   on either side. Reuse U at C, keeping discarded visits in the scan log. *)
let LH_PAINT_SCAN = new_recursive_definition LH_TERM_RECURSION
 `(!A:num->lh_term->bool C:num->lh_term->bool U:num->lh_term->lh_term g n i.
     lh_paint_scan A C U g n (lh_var i) = lh_var i) /\
  (!A C U g n l. lh_paint_scan A C U g n (lh_sort_tm l) = lh_sort_tm l) /\
  (!A C U g n f us. lh_paint_scan A C U g n (lh_const_tm f us) = lh_const_tm f us) /\
  (!A C U g n a x. lh_paint_scan A C U g n (lh_apply a x) =
     if A n (lh_apply a x) then lh_const_tm g []
     else if C n (lh_apply a x) then U n (lh_apply a x)
     else lh_apply (lh_paint_scan A C U g n a) (lh_paint_scan A C U g n x)) /\
  (!A C U g n a b. lh_paint_scan A C U g n (lh_lam_tm a b) =
     lh_lam_tm (lh_paint_scan A C U g n a) (lh_paint_scan A C U g (SUC n) b)) /\
  (!A C U g n a b. lh_paint_scan A C U g n (lh_pi_tm a b) =
     lh_pi_tm (lh_paint_scan A C U g n a) (lh_paint_scan A C U g (SUC n) b)) /\
  (!A C U g n a x b. lh_paint_scan A C U g n (lh_let a x b) =
     lh_let (lh_paint_scan A C U g n a) (lh_paint_scan A C U g n x) (lh_paint_scan A C U g (SUC n) b)) /\
  (!A C U g n f i t. lh_paint_scan A C U g n (lh_proj_tm f i t) =
     lh_proj_tm f i (lh_paint_scan A C U g n t)) /\
  (!A C U g n i. lh_paint_scan A C U g n (lh_numeral i) = lh_numeral i) /\
  (!A C U g n bs. lh_paint_scan A C U g n (lh_string bs) = lh_string bs)`;;

let LH_WALK_CONST = prove
 (`!e s p q n f us.
    lh_walk e s p q n [] [] (lh_const_tm f us) = ([],lh_const_tm f us)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_WALK; LH_VISIT; LET_DEF; LET_END_DEF; LENGTH;
    LE; LH_CALL; LH_APPS] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ASM_REWRITE_TAC[LH_FIRST_N; LIST_OF_SEQ; ALL]);;

let LH_APPEARS = new_definition
 `lh_appears e s p q n t B <=>
    ?gs us qs f. lh_exact_hit (\a. lh_walk e s p q n [] [] a) p q n t gs us qs f /\
                 lh_call f us qs = B`;;

let LH_SCAN_AT_NODE = prove
 (`!e s p q n a x fs ps keys hits.
    let scan = \t. lh_walk e s p q n [] [] t in
    lh_discovery e s p q fs ps keys hits /\
    (!h. MEM h (FST (scan (lh_apply a x))) ==> MEM h hits) /\
    ~(?B. lh_appears e s p q n (lh_apply a x) B)
    ==> SND (scan (lh_apply a x)) = lh_apply (SND (scan a)) (SND (scan x))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_APPEARS] THEN REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SCAN_APPLY)) THEN MESON_TAC[]);;

let LH_SCANNED_TERM = new_definition
 `lh_scanned_term e s p q n t = SND (lh_walk e s p q n [] [] t)`;;

let LH_VISITS_IN = new_definition
 `lh_visits_in e s p q hits n t <=>
    !h. MEM h (FST (lh_walk e s p q n [] [] t)) ==> MEM h hits`;;

let LH_VISITS_APPLY = prove
 (`!e s p q hits n a x.
    lh_visits_in e s p q hits n (lh_apply a x)
    ==> lh_visits_in e s p q hits n a /\ lh_visits_in e s p q hits n x`,
  REWRITE_TAC[LH_VISITS_IN] THEN REPEAT GEN_TAC THEN
  MP_TAC(CONJUNCT1 (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WALK_APPLY_CASES))) THEN
  MESON_TAC[]);;

let LH_SUPPLIED_NO_TARGET = prove
 (`!e s p q n t B. ~lh_under n t B ==> ~lh_appears e s p q n t B`,
  REWRITE_TAC[LH_APPEARS; LH_EXACT_HIT; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[LH_UNDER_ROOT; LH_UNDER_WEAKEN]);;
