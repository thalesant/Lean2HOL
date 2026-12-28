(* A successful observation at a product forces an actual input.
   A masked product and an empty domain admit no such observation. *)
let LH_FOLLOW_PI = prove
 (`!k:num->A->bool w r N J G d h a c xs ds b is.
    lh_follow k (lh_notes k w r N J G d h (lh_pi_tm a c)) xs ds b is
    ==> ?x ys es. xs = CONS x ys /\ ds = CONS (lh_eval k w r d a) es /\
          x IN lh_el k (lh_eval k w r d a) /\
          lh_follow k (lh_notes k w r N J G (lh_push x d) (lh_push {} h) c) ys es b is`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_NOTES; LH_MASK] THEN COND_CASES_TAC THENL
   [MESON_TAC[LH_PURE_NO_END; LH_PURE_EMPTY]; ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `ys:A list` SUBST1_TAC))
   (SPEC `xs:A list` list_CASES) THENL
   [REWRITE_TAC[LH_FOLLOW; LH_PRODUCT_NOTES; IN_INSERT; IN_ELIM_THM;
      distinctness "lh_note"];
    REWRITE_TAC[LH_FOLLOW_PRODUCT] THEN MESON_TAC[]]);;

let LH_CARRY_PI = prove
 (`!k:num->A->bool w r N J G ps base P g ctx d h a c xs ds b is.
    lh_paint_frame k w r N ps base ctx d h /\
    (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_carries k w r N J G ps P g ctx d h (lh_pi_tm a c) xs ds b is
    ==> ?x ys es. xs = CONS x ys /\ ds = CONS (lh_eval k w r d a) es /\
          x IN lh_el k (lh_eval k w r d a) /\
          lh_paint_frame k w r N ps base (lh_ext ctx a) (lh_push x d) (lh_push {} h) /\
          lh_carries k w r N J G ps P g (lh_ext ctx a)
            (lh_push x d) (lh_push {} h) c ys es b is`,
  REWRITE_TAC[LH_CARRIES; LH_PAINTED] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBST_ALL_TAC(ASSUME `t = lh_pi_tm x y`) THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d x = lh_eval k w r d a` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_PAINT_VALUE THEN
    MAP_EVERY EXISTS_TAC [`P:lh_term->bool`;`g:num`;
      `LENGTH (ctx:lh_entry list) - LENGTH (ps:lh_entry list)`;`base:num->A`] THEN
    ASM_MESON_TAC[LH_PAINT_FRAME]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_FOLLOW_PI) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A` (X_CHOOSE_THEN `vs:A list`
    (X_CHOOSE_THEN `es:A list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`v:A`;`vs:A list`;`es:A list`] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`N:A->bool`;
     `ps:lh_entry list`;`base:num->A`;`ctx:lh_entry list`;`d:num->A`;
     `h:num->A lh_note->bool`;`a:lh_term`;`v:A`] LH_PAINT_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `y:lh_term` THEN ASM_REWRITE_TAC[]);;
