(* Keep the first domain separately. The walk may be empty because
   of a later field, while that first domain still affects the label. *)
let LH_CTOR_MEANING = new_definition
 `lh_ctor_meaning (k:num->A->bool) v r d c =
    ((\n. lh_written_view k v r d n (lh_fields c)),
     (\js ys. ?u. lh_walk_fields k v r d (lh_fields c) ys u /\
                  MAP (lh_eval k v r u) (lh_results c) = js))`;;

let LH_CTOR_MEANINGS = new_definition
 `lh_ctor_meanings (k:num->A->bool) v r d f = MAP (lh_ctor_meaning k v r d) (lh_ctors f)`;;

let LH_PARALLEL_FIRST = prove
 (`!zs k:num->A->bool w r d w' r' u bs f:(num->A)->B g.
    lh_parallel k w r d zs w' r' u bs f g ==>
    !n. lh_written_view k w r d n zs = lh_written_view k w' r' u n bs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PARALLEL] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_WRITTEN_VIEW; NOT_CONS_NIL; HD; LH_ENTRY_INJ;
    MESON[SELECT_REFL] `!x:A. (@y. x = y) = x`]);;

let LH_PARALLEL_MEANING = prove
 (`!k:num->A->bool w r d a w' r' u b.
    lh_parallel k w r d (lh_fields a) w' r' u (lh_fields b)
      (\v. MAP (lh_eval k w r v) (lh_results a))
      (\v. MAP (lh_eval k w' r' v) (lh_results b))
    ==> lh_ctor_meaning k w r d a = lh_ctor_meaning k w' r' u b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LH_CTOR_MEANING; PAIR_EQ; FUN_EQ_THM] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_PARALLEL_FIRST];
    MP_TAC(ISPECL [`lh_fields a`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
      `d:num->A`;`w':lh_symbol->A list->A`;`r':num->num`;`u:num->A`;`lh_fields b`;
      `\v. MAP (lh_eval (k:num->A->bool) w r v) (lh_results a)`;
      `\v. MAP (lh_eval (k:num->A->bool) w' r' v) (lh_results b)`] LH_PARALLEL_WALK) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let LH_PAIRED_MAP = prove
 (`!xs:A list ys:B list p f:A->C g:B->C.
    ALL2 p xs ys /\ (!x y. MEM x xs /\ MEM y ys /\ p x y ==> f x = g y)
    ==> MAP f xs = MAP g ys`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2; MAP; MEM; CONS_11] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
