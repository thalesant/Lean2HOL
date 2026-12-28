(* The clean endpoint cannot manufacture an occurrence. *)
let LH_PAINT_CLEAN = prove
 (`!k:num->A->bool w r N J G d h names P g n t u xs ds b js.
    lh_painted P g n t u /\ lh_absent names t /\
    (!p. P p ==> ~lh_absent names p) /\
    (!i ns. ~MEM i names ==> lh_pure (G (lh_global i ns))) /\
    (!bs. lh_pure (G (lh_bytes bs))) /\ (!i. lh_pure (h i))
    ==> ~lh_follow k (lh_notes k w r N J G d h u) xs ds b js`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `u:lh_term = t` SUBST1_TAC THENL
   [ASM_MESON_TAC[LH_PAINT_ABSENT]; MATCH_MP_TAC LH_PURE_NO_END] THEN
  MATCH_MP_TAC LH_CLEAN_NOTES THEN EXISTS_TAC `names:num list` THEN ASM_REWRITE_TAC[]);;

(* Beta uses typing and semantic equality on the original terms only. *)
let LH_PAINT_BETA = prove
 (`!k:num->A->bool w r N J G d h base P g n a b x a' b' x'.
    lh_painted P g n a a' /\ lh_painted P g (SUC n) b b' /\
    lh_painted P g n x x' /\ lh_shifted base n d /\
    (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\
    ~(N (lh_eval k w r d (lh_lam_tm a b))) /\
    lh_eval k w r d x IN lh_el k (lh_eval k w r d a) /\
    lh_eval k w r d (lh_apply (lh_lam_tm a b) x) = lh_eval k w r d (lh_plug x b)
    ==> lh_painted P g n (lh_plug x b) (lh_plug x' b') /\
        lh_notes k w r N J G d h (lh_apply (lh_lam_tm a' b') x') =
        lh_notes k w r N J G d h (lh_plug x' b')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t u. lh_painted P g n t u
    ==> lh_eval (k:num->A->bool) w r d u = lh_eval k w r d t` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PAINT_VALUE]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_painted P g n (lh_lam_tm a b) (lh_lam_tm a' b')` ASSUME_TAC THENL
   [REWRITE_TAC[LH_PAINTED] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_painted P g n (lh_apply (lh_lam_tm a b) x) (lh_apply (lh_lam_tm a' b') x')` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[LH_PAINTED] THEN DISJ2_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_painted P g n (lh_plug x b) (lh_plug x' b')` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PAINT_PLUG]; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC LH_NOTES_BETA THEN ASM_MESON_TAC[]);;

(* A parameter supplies the head, the template supplies the argument.
   Marking this application leaves a separate use of the head alone. *)
let LH_PAINT_MIXED = prove
 (`!k:num->A->bool w r N J G d h i t g tag.
    h i = {} /\ G (lh_global g []) = {lh_stop tag []} /\
    ~N (w (lh_global g []) [])
    ==> lh_painted (\p. p = lh_apply (lh_var i) t) g 0
          (lh_apply (lh_var i) t) (lh_const_tm g []) /\
        lh_notes k w r N J G d h (lh_apply (lh_var i) t) = {} /\
        lh_follow k (lh_notes k w r N J G d h (lh_const_tm g [])) [] [] tag [] /\
        (!z. lh_painted (\p. p = lh_apply (lh_var i) t) g 0 (lh_var i) z ==> z = lh_var i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_PAINTED; LH_WEAKEN_ZERO; LH_NOTES; LH_MASK; LH_EVAL; MAP;
    LH_ASK; NOT_IN_EMPTY; EMPTY_GSPEC; LH_FOLLOW_END] THEN
  CONJ_TAC THENL [MESON_TAC[]; SET_TAC[]]);;
