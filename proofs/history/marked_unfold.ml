(* Use ordinary equality only on the raw site. A painted redex or
   its residual can mention a symbol outside the checked signature. *)
let LH_MARKED_LIFT = prove
 (`!k:num->A->bool w r N J G d h P g n x y base.
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_eval k w r d x = lh_eval k w r d y /\
    (!t. lh_painted P g n x t ==> ?u. lh_painted P g n y u /\
         lh_notes k w r N J G d h t = lh_notes k w r N J G d h u)
    ==> lh_marked_step k w r N J G d h P g n x y`,
  REWRITE_TAC[LH_MARKED_STEP; LH_DECORATED; PAIR_EQ] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:lh_term`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN EXISTS_TAC `u:lh_term` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[LH_PAINT_VALUE]);;

let LH_MARKED_MASK = prove
 (`!k:num->A->bool w r N J G d h P g n x y base.
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\
    lh_eval k w r d x = lh_eval k w r d y /\ N (lh_eval k w r d x)
    ==> lh_marked_step k w r N J G d h P g n x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_MARKED_LIFT THEN
  EXISTS_TAC `base:num->A` THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `y:lh_term` THEN REWRITE_TAC[LH_PAINT_ID] THEN
  SUBGOAL_THEN `!z. N (lh_eval (k:num->A->bool) w r d z)
    ==> lh_notes k w r N J G d h z = {}` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_NOTES_ADMISSIBLE; LH_ADMISSIBLE]; ASM_MESON_TAC[LH_PAINT_VALUE]]);;

let LH_MARKED_FIXED = prove
 (`!k:num->A->bool w r N J G d h P g n x y.
    (!t. lh_painted P g n x t ==> t = x) /\
    lh_eval k w r d x = lh_eval k w r d y /\
    lh_notes k w r N J G d h x = lh_notes k w r N J G d h y
    ==> lh_marked_step k w r N J G d h P g n x y`,
  REWRITE_TAC[LH_MARKED_STEP; LH_DECORATED; PAIR_EQ] THEN MESON_TAC[LH_PAINT_ID]);;

let LH_MARKED_LET = prove
 (`!k:num->A->bool w r N J G d h P g n base a x b.
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_eval k w r d (lh_let a x b) = lh_eval k w r d (lh_plug x b)
    ==> lh_marked_step k w r N J G d h P g n (lh_let a x b) (lh_plug x b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_MARKED_LIFT THEN
  EXISTS_TAC `base:num->A` THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [LH_PAINTED] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':lh_term` (X_CHOOSE_THEN `x':lh_term`
    (X_CHOOSE_THEN `b':lh_term` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `lh_plug x' b'` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LH_PAINT_LET THEN ASM_REWRITE_TAC[]);;

let LH_MARKED_BETA = prove
 (`!k:num->A->bool w r N J G d h P g n base a x b e.
    lh_inert_cuts e P /\
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\
    ~(N (lh_eval k w r d (lh_lam_tm a b))) /\
    lh_eval k w r d x IN lh_el k (lh_eval k w r d a) /\
    lh_eval k w r d (lh_apply (lh_lam_tm a b) x) = lh_eval k w r d (lh_plug x b)
    ==> lh_marked_step k w r N J G d h P g n (lh_apply (lh_lam_tm a b) x) (lh_plug x b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_MARKED_LIFT THEN
  EXISTS_TAC `base:num->A` THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`P:lh_term->bool`;`g:num`;`n:num`;`lh_lam_tm a b`;
    `x:lh_term`;`t:lh_term`] LH_MOVING_PAINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LH_MOVING; LH_TIP; distinctness "lh_term"]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:lh_term` (X_CHOOSE_THEN `x':lh_term`
    (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  GEN_REWRITE_TAC LAND_CONV [LH_PAINTED] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':lh_term` (X_CHOOSE_THEN `b':lh_term` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `lh_plug x' b'` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LH_PAINT_BETA THEN MAP_EVERY EXISTS_TAC [`base:num->A`;`a:lh_term`] THEN ASM_REWRITE_TAC[]);;

(* Use the typed watch on the raw terms alone. Its ordinary value and
   nonmasking conclusions suffice even when the argument was painted. *)
let LH_MARKED_UNFOLD = prove
 (`!k:num->A->bool w exp m r cap ctx N J G d h base P g n e p x y t.
    lh_watch k w exp m r cap ctx N J G d h /\ (!z. p z ==> lh_derives exp m r cap z) /\
    p (lh_eq ctx x y t) /\ lh_unfold exp m r cap p ctx x y t /\
    lh_inert_cuts e P /\ lh_shifted base n d /\
    (!z. P z ==> lh_eval k w r base z = w (lh_global g []) [])
    ==> lh_marked_step k w r N J G d h P g n x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d x = lh_eval k w r d y /\
    lh_eval k w r d x IN lh_el k (lh_eval k w r d t)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_WATCH_VALUE]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_notes (k:num->A->bool) w r N J G d h x = lh_notes k w r N J G d h y`
   ASSUME_TAC THENL [ASM_MESON_TAC[LH_UNFOLD_NOTES]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_UNFOLD]) THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_MARKED_LET THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_MARKED_BETA THEN
    MAP_EVERY EXISTS_TAC [`base:num->A`;`e:lh_item list`] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_WATCH]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LH_BETA_UNMASKED THEN
      MAP_EVERY EXISTS_TAC [`exp:lh_item list`;`m:num`;`cap:num`;`ctx:lh_entry list`;
        `p:lh_goal->bool`;`d':lh_term`] THEN ASM_MESON_TAC[LH_HAS];
      ASM_MESON_TAC[LH_WATCH_VALUE; LH_HAS]; ASM_MESON_TAC[]];
    MATCH_MP_TAC LH_MARKED_FIXED THEN ASM_REWRITE_TAC[LH_PAINTED];
    MATCH_MP_TAC LH_MARKED_FIXED THEN ASM_REWRITE_TAC[LH_PAINTED]]);;
