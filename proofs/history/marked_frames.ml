(* Preserve both coordinates at each intermediate application. Only
   the raw redex is subject to the source typing requirements. *)
let LH_MARKED_STEP = new_definition
 `lh_marked_step (k:num->A->bool) w r N J G d h P g n a b <=>
    !t. lh_painted P g n a t
        ==> ?u. lh_painted P g n b u /\
                lh_decorated k w r N J G d h t = lh_decorated k w r N J G d h u`;;

let LH_MARKED_STEP_REFL = prove
 (`!k:num->A->bool w r N J G d h P g n a. lh_marked_step k w r N J G d h P g n a a`,
  REWRITE_TAC[LH_MARKED_STEP] THEN MESON_TAC[]);;

let LH_MARKED_STEP_APPLY = prove
 (`!k:num->A->bool w r N J G d h P g n e a b x y.
    lh_inert_cuts e P /\ lh_moving e a /\
    lh_marked_step k w r N J G d h P g n a b /\ lh_marked_step k w r N J G d h P g n x y
    ==> lh_marked_step k w r N J G d h P g n (lh_apply a x) (lh_apply b y)`,
  REWRITE_TAC[LH_MARKED_STEP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`P:lh_term->bool`;`g:num`;`n:num`;`a:lh_term`;
    `x:lh_term`;`t:lh_term`] LH_MOVING_PAINT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:lh_term` (X_CHOOSE_THEN `z:lh_term` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `f':lh_term` STRIP_ASSUME_TAC o
    C MATCH_MP (ASSUME `lh_painted P g n a f`) o SPEC `f:lh_term`) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `z':lh_term` STRIP_ASSUME_TAC o
    C MATCH_MP (ASSUME `lh_painted P g n x z`) o SPEC `z:lh_term`) THEN
  EXISTS_TAC `lh_apply f' z'` THEN RULE_ASSUM_TAC(REWRITE_RULE[LH_DECORATED; PAIR_EQ]) THEN
  ASM_REWRITE_TAC[LH_PAINTED; LH_DECORATED; LH_NOTES; LH_EVAL] THEN ASM_MESON_TAC[]);;

let LH_MARKED_STEP_PROJ = prove
 (`!k:num->A->bool w r N J G d h P g n f j x y.
    lh_marked_step k w r N J G d h P g n x y
    ==> lh_marked_step k w r N J G d h P g n (lh_proj_tm f j x) (lh_proj_tm f j y)`,
  REWRITE_TAC[LH_MARKED_STEP; LH_PAINTED; LH_DECORATED; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `a:lh_term` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:lh_term`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:lh_term` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `lh_proj_tm f j b` THEN ASM_REWRITE_TAC[LH_NOTES; LH_EVAL] THEN ASM_MESON_TAC[]);;

let LH_MARKED_STEP_SUCCS = prove
 (`!l k:num->A->bool w r N J G d h P g n e exp x y.
    lh_inert_cuts e P /\ lh_moving e (lh_sym exp lh_r_s) /\
    lh_marked_step k w r N J G d h P g n x y
    ==> lh_marked_step k w r N J G d h P g n (lh_succs exp l x) (lh_succs exp l y)`,
  REWRITE_TAC[LH_SUCCS] THEN INDUCT_TAC THEN REWRITE_TAC[ITER] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_MARKED_STEP_APPLY THEN
  EXISTS_TAC `e:lh_item list` THEN ASM_REWRITE_TAC[LH_MARKED_STEP_REFL] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let LH_MARKED_STEP_BINARY = prove
 (`!k:num->A->bool w r N J G d h P g n e exp op a b x y.
    lh_inert_cuts e P /\ lh_moving e (lh_sym exp op) /\
    lh_marked_step k w r N J G d h P g n a b /\ lh_marked_step k w r N J G d h P g n x y
    ==> lh_marked_step k w r N J G d h P g n (lh_binary exp op a x) (lh_binary exp op b y)`,
  REWRITE_TAC[LH_BINARY; LH_APPS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_MARKED_STEP_APPLY THEN EXISTS_TAC `e:lh_item list` THEN
  ASM_REWRITE_TAC[LH_MOVING_APPLY] THEN MATCH_MP_TAC LH_MARKED_STEP_APPLY THEN
  EXISTS_TAC `e:lh_item list` THEN ASM_REWRITE_TAC[LH_MARKED_STEP_REFL]);;

let LH_MARKED_STEP_FRAME = prove
 (`!k:num->A->bool w r N J G d h P g n e exp m cap p ctx u v a x y t.
    lh_active_names e exp /\ lh_inert_cuts e P /\ lh_moving e u /\
    lh_marked_step k w r N J G d h P g n u v /\ lh_frame exp m r cap p ctx u v a x y t
    ==> lh_marked_step k w r N J G d h P g n x y`,
  REWRITE_TAC[LH_FRAME] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC LH_MARKED_STEP_APPLY THEN ASM_MESON_TAC[LH_MARKED_STEP_REFL];
    ASM_MESON_TAC[LH_MARKED_STEP_PROJ];
    MATCH_MP_TAC LH_MARKED_STEP_APPLY THEN EXISTS_TAC `e:lh_item list` THEN
    ASM_REWRITE_TAC[LH_MARKED_STEP_REFL] THEN ASM_MESON_TAC[LH_MOVING_MAJOR];
    MATCH_MP_TAC LH_MARKED_STEP_APPLY THEN EXISTS_TAC `e:lh_item list` THEN
    ASM_REWRITE_TAC[LH_MARKED_STEP_REFL] THEN ASM_MESON_TAC[LH_MOVING_MAJOR];
    ALL_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LH_MARKED_STEP_BINARY THEN EXISTS_TAC `e:lh_item list` THEN
  ASM_REWRITE_TAC[LH_MARKED_STEP_REFL] THEN (CONJ_TAC THENL
   [ASM_MESON_TAC[LH_MOVING_ROLE; MEM];
    MATCH_MP_TAC LH_MARKED_STEP_SUCCS THEN EXISTS_TAC `e:lh_item list` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LH_MOVING_ROLE THEN EXISTS_TAC `CONS k' lh_nat_roles` THEN
    ASM_REWRITE_TAC[LH_NAT_ROLES; MEM] THEN ASM_MESON_TAC[LH_NAT_ROLES]]));;
