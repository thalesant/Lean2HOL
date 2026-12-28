let LH_PAINT_APPEND = prove
 (`!xs ys zs ws P g n.
    ALL2 (lh_painted P g n) xs ys /\ ALL2 (lh_painted P g n) zs ws
    ==> ALL2 (lh_painted P g n) (APPEND xs zs) (APPEND ys ws)`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2; APPEND] THEN
  ASM_MESON_TAC[]);;

let LH_PAINT_LIST_VALUE = prove
 (`!xs ys k:num->A->bool w r d base P g n.
    ALL2 (lh_painted P g n) xs ys /\ lh_shifted base n d /\
    (!p. P p ==> lh_eval k w r base p = w (lh_global g []) [])
    ==> MAP (lh_eval k w r d) xs = MAP (lh_eval k w r d) ys`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL2; MAP; CONS_11] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_PAINT_VALUE]);;

(* Values for the row come from the legal unmarked application.
   Read notes by position on its residual. No typing of g is used. *)
let LH_PAINT_ROW = prove
 (`!k:num->A->bool w r N J G d h base P g n args args' xs xs' t.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_scope (LENGTH (APPEND args xs)) t /\
    ALL2 (lh_painted P g n) args args' /\ ALL2 (lh_painted P g n) xs xs'
    ==> lh_painted P g n (lh_open_many (APPEND args xs) t)
                         (lh_open_many (APPEND args' xs') t) /\
        lh_row_notes k w r N J G (lh_row_values (E o lh_feed lh_var args))
          (R o lh_feed lh_var args') t (MAP E xs) (lh_vector_notes R xs') =
        R (lh_open_many (APPEND args' xs') t)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_PAINT_OPEN THEN ASM_SIMP_TAC[LH_PAINT_APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `MAP (lh_eval (k:num->A->bool) w r d) args = MAP (lh_eval k w r d) args' /\
                MAP (lh_eval k w r d) xs = MAP (lh_eval k w r d) xs'`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_PAINT_LIST_VALUE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM LH_FEED_VALUES] THEN
  REWRITE_TAC[LH_FEED_VALUES; LH_OPEN_ROW]);;
