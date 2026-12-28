(* Even on a fixed list of ordinary values, a function on the raw
   syntax cannot in general supply the observations for both positions. *)
let LH_TWO_SLICES = prove
 (`!P:lh_term->A lh_note->bool x y.
    lh_slice (lh_vector_notes P [x;y]) 0 = P x /\
    lh_slice (lh_vector_notes P [x;y]) (SUC 0) = P y`,
  SIMP_TAC[LH_SLICE_VECTOR; LENGTH; LT_0; LT_SUC; EL; HD; TL]);;

let LH_SPLIT_VECTOR = prove
 (`!P:lh_term->A lh_note->bool x y.
    ~(P x = P y) ==> ~(?Q. lh_vector_notes Q [x;x] = lh_vector_notes P [x;y])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(X_CHOOSE_TAC `Q:lh_term->A lh_note->bool`) THEN
  MP_TAC(ISPECL [`Q:lh_term->A lh_note->bool`; `x:lh_term`; `x:lh_term`] LH_TWO_SLICES) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_TWO_SLICES]);;

let LH_PAINT_DUPLICATE = prove
 (`!k:num->A->bool w r N J G d h i t g tag.
    let x = lh_apply (lh_var i) t and y = lh_const_tm g [] in
    let P = lh_notes k w r N J G d h and E = lh_eval k w r d in
    h i = {} /\ G (lh_global g []) = {lh_stop tag []} /\ ~N (w (lh_global g []) []) /\
    E x = w (lh_global g []) []
    ==> ALL2 (lh_painted (\a. a = x) g 0) [x;x] [x;y] /\
        MAP E [x;x] = MAP E [x;y] /\
        ~(?Q. lh_vector_notes Q [x;x] = lh_vector_notes P [x;y])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `w:lh_symbol->A list->A`; `r:num->num`;
    `N:A->bool`; `J:num->num`; `G:lh_symbol->A lh_note->bool`; `d:num->A`;
    `h:num->A lh_note->bool`; `i:num`; `t:lh_term`; `g:num`; `tag:num`] LH_PAINT_MIXED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ALL2; LH_PAINT_ID; MAP] THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_EVAL; MAP];
    MATCH_MP_TAC LH_SPLIT_VECTOR THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[LH_NOTES; LH_MASK; LH_EVAL; MAP] THEN SET_TAC[]]);;

(* Plugging creates a second occurrence of x. Only the pre-existing
   occurrence was selected. This is a syntax test of the residual. *)
let LH_DUPLICATE_PLUG = prove
 (`!g c.
    let x = lh_apply (lh_var 0) (lh_var 1) and y = lh_const_tm g [] in
    let body = \z. lh_call c [] [lh_apply (lh_var 0) (lh_var 2); z] in
    let raw = body (lh_weaken 1 x) and marked = body y in
    lh_painted (\a. a = x) g 1 raw marked /\
    lh_plug (lh_var 0) raw = lh_call c [] [x;x] /\
    lh_plug (lh_var 0) marked = lh_call c [] [x;y]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; LH_CALL] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LH_PAINT_ARGUMENTS THEN
    REWRITE_TAC[LH_PAINT_ID; ALL2; LH_WEAKEN_ONE; LH_RENAME] THEN
    ONCE_REWRITE_TAC[LH_PAINTED] THEN DISJ1_TAC THEN
    REWRITE_TAC[UNWIND_THM2; LH_WEAKEN_ONE; LH_RENAME];
    REWRITE_TAC[LH_APPS; LH_WEAKEN_ONE; LH_RENAME; LH_PLUG; LH_SUB;
      ARITH_RULE `2 = SUC (SUC 0)`; ARITH_RULE `1 = SUC 0`; LH_PUSH]]);;

let LH_DUPLICATE_TEST = prove
 (`!k:num->A->bool a b g.
    let x = lh_apply (lh_var 0) (lh_var 1) and y = lh_const_tm g [] in
    let w = \z (xs:A list). lh_app k a b and d = lh_push a (\i. b) in
    let G = \z. {lh_stop 0 ([]:A list)} in
    let P = lh_notes k w I (\z. F) I G d (\i. {}) and E = lh_eval k w I d in
    ALL2 (lh_painted (\p. p = x) g 0) [x;x] [x;y] /\ MAP E [x;x] = MAP E [x;y] /\
    ~(?Q. lh_vector_notes Q [x;x] = lh_vector_notes P [x;y])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PAINT_DUPLICATE) THEN
  EXISTS_TAC `0` THEN REWRITE_TAC[LH_EVAL; LH_PUSH; ARITH_RULE `1 = SUC 0`]);;

(* Row de Bruijn indices run backwards through the field list.
   The two selectors work even for identical ordinary field values. *)
let LH_POSITION_TEST = prove
 (`!k:num->A->bool w r N J G d h j a P x y.
    let z = lh_build_notes j [a;a] (lh_vector_notes P [x;y]) in
    lh_read_notes j z (lh_row_notes k w r N J G d h (lh_var 0)) = P y /\
    lh_read_notes j z (lh_row_notes k w r N J G d h (lh_var 1)) = P x`,
  SIMP_TAC[LET_DEF; LET_END_DEF; LH_READ_BUILD; LH_ROW_FLOW] THEN
  REWRITE_TAC[LH_ROW_NOTES; LH_NOTES; LH_FIELD_NOTES; LENGTH;
    ARITH_RULE `1 = SUC 0`; LT_SUC; LT_0; SUB_SUC; SUB_0; LH_TWO_SLICES]);;
