let LH_PAINT_READ = prove
 (`!k:num->A->bool w r N J G d h base P g n args args' xs xs' t j.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_scope (LENGTH (APPEND args xs)) t /\
    ALL2 (lh_painted P g n) args args' /\ ALL2 (lh_painted P g n) xs xs'
    ==> lh_painted P g n (lh_open_many (APPEND args xs) t)
                         (lh_open_many (APPEND args' xs') t) /\
        lh_read_notes j (lh_build_notes j (MAP E xs) (lh_vector_notes R xs'))
          (lh_row_notes k w r N J G (lh_row_values (E o lh_feed lh_var args))
            (R o lh_feed lh_var args') t) =
        R (lh_open_many (APPEND args' xs') t)`,
  SIMP_TAC[LET_DEF; LET_END_DEF; LH_READ_BUILD; LH_ROW_FLOW] THEN
  MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PAINT_ROW]);;

let LH_PAINT_EL = prove
 (`!xs ys P g n i.
    ALL2 (lh_painted P g n) xs ys /\ i < LENGTH xs
    ==> i < LENGTH ys /\ lh_painted P g n (EL i xs) (EL i ys)`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL2; LENGTH; CONJUNCT1 LT] THEN
  REPEAT GEN_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[EL; HD; TL; LT_0; LT_SUC] THEN ASM_MESON_TAC[]);;

let LH_PAINT_PROJECT = prove
 (`!k:num->A->bool w r N J G d h base P g n f i z z' xs ys.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    (!j. lh_admissible N (d j) (h j)) /\
    lh_painted P g n z z' /\ ALL2 (lh_painted P g n) xs ys /\ i < LENGTH xs /\
    E (lh_proj_tm f i z) = E (EL i xs) /\
    R z' = lh_build_notes (J f) (MAP E xs) (lh_vector_notes R ys)
    ==> lh_painted P g n (EL i xs) (EL i ys) /\ R (lh_proj_tm f i z') = R (EL i ys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH (ys:lh_term list) /\ lh_painted P g n (EL i xs) (EL i ys)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_PAINT_EL]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `lh_painted P g n (lh_proj_tm f i z) (lh_proj_tm f i z')` ASSUME_TAC THENL
   [REWRITE_TAC[LH_PAINTED] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d (lh_proj_tm f i z') = lh_eval k w r d (EL i ys)`
    ASSUME_TAC THENL [ASM_MESON_TAC[LH_PAINT_VALUE]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_NOTES; LH_SELECT_BUILD; LH_SLICE_VECTOR; LH_MASK_LAWS; LH_NOTES_ADMISSIBLE]);;

let LH_PAINT_LET = prove
 (`!k:num->A->bool w r N J G d h P g n a x b x' b'.
    lh_painted P g n x x' /\ lh_painted P g (SUC n) b b'
    ==> lh_painted P g n (lh_plug x b) (lh_plug x' b') /\
        lh_notes k w r N J G d h (lh_let a x' b') = lh_notes k w r N J G d h (lh_plug x' b')`,
  SIMP_TAC[LH_NOTES; LH_NOTES_PLUG; LH_PAINT_PLUG]);;
