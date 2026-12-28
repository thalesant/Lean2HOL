(* Use the original spine for every typing and mask test. Only the
   observation vector is read from the marked arguments. *)
let LH_PAINTED_ASKS = prove
 (`!xs ys k:num->A->bool w e m r cap ctx N J G d h p f a b q u base P g n.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ctx d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_spine r cap p ctx f a xs b /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    ALL2 (lh_painted P g n) xs ys /\ E u = E f /\ R u = lh_mask N (E f) q
    ==> R (lh_apps u ys) = lh_mask N (E (lh_apps f xs)) (lh_asks (MAP E xs) (MAP R ys) q)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_SPINE; LH_APPS; ALL2; LH_ASKS; MAP; HD; TL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  SUBGOAL_THEN `~N (lh_eval (k:num->A->bool) w r d f)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_SPINE_HEAD_UNMASKED THEN MAP_EVERY EXISTS_TAC
     [`e:lh_item list`;`m:num`;`cap:num`;`ctx:lh_entry list`;`p:lh_goal->bool`;
      `d':lh_term`;`t'':lh_term`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d h' = lh_eval k w r d h` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PAINT_VALUE]; ALL_TAC] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`ctx:lh_entry list`;
    `p:lh_goal->bool`;`lh_plug h t''`;`b:lh_term`;`base:num->A`;`P:lh_term->bool`;`g:num`;`n:num`] THEN
  ASM_REWRITE_TAC[LH_NOTES; LH_MASK; LH_EVAL]);;

let LH_PAINTED_PREFIX = prove
 (`!k:num->A->bool w e m r cap ctx N J G d h p c us xs b ys base P g n.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ctx d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_prefix e m r cap p ctx c us xs b /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    ALL2 (lh_painted P g n) xs ys
    ==> R (lh_call c us ys) = lh_mask N (E (lh_call c us xs))
          (lh_asks (MAP E xs) (MAP R ys) (G (lh_global c (MAP (lh_leval r) us))))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PREFIX; LH_CALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PAINTED_ASKS) THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`ctx:lh_entry list`;
    `p:lh_goal->bool`;`a:lh_term`;`b:lh_term`;`base:num->A`;`P:lh_term->bool`;`g:num`;`n:num`] THEN
  ASM_REWRITE_TAC[LH_NOTES]);;

let LH_PAINTED_SLOTS = prove
 (`!xs ys k:num->A->bool w r N J G d h base P g n.
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\ ALL2 (lh_painted P g n) xs ys
    ==> ALL2 (lh_admissible N) (MAP (lh_eval k w r d) xs)
          (MAP (lh_notes k w r N J G d h) ys)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LH_PAINT_LIST_VALUE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[LH_SLOT_ADMISSIBLE]);;

let LH_POSITION_VECTOR = prove
 (`!R:lh_term->A lh_note->bool ys.
    lh_slot_vector (MAP R ys) = lh_vector_notes R ys`,
  REWRITE_TAC[LH_SLOT_VECTOR; LH_VECTOR_NOTES; LENGTH_MAP; EXTENSION; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `FST (x:num#A lh_note) < LENGTH (ys:lh_term list)` THEN
  ASM_SIMP_TAC[EL_MAP]);;
