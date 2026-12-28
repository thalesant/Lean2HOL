let LH_QUOTIENT_REDEX = prove
 (`!k:num->A->bool w e m r cap ctx N G d p x y t.
    lh_quot_observers k w e m r cap ctx N G d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\ lh_quot_beta e m r cap p ctx x y t
    ==> ?u a rel z f method1 j.
         x = lh_apply f (lh_call (lh_id_of e lh_r_mk) [u] [a;rel;z]) /\
         y = lh_apply method1 z /\ lh_qmajor e f /\
         lh_q_context N (lh_eval k w r d) G e r j u a rel z f /\
         ((?b. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;b;method1]) \/
          (?v b h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;method1;h]))`,
  REWRITE_TAC[LH_QUOT_OBSERVERS; LET_DEF; LET_END_DEF; LH_QUOT_BETA] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `z = lh_call (lh_id_of e lh_r_mk) [u] [a;d';w']` SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:lh_goal->bool`;`u:lh_level`;`a:lh_term`;
     `d':lh_term`;`w':lh_term`;`q:lh_term`;`f:lh_term`;`t:lh_term`]) THEN
  (ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
     DISCH_THEN(X_CHOOSE_TAC `j:num`)]) THEN
  MAP_EVERY EXISTS_TAC [`u:lh_level`;`a:lh_term`;`d':lh_term`;`w':lh_term`;`f:lh_term`] THENL
   [EXISTS_TAC `h:lh_term`; EXISTS_TAC `l:lh_term`] THEN
  EXISTS_TAC `j:num` THEN ASM_MESON_TAC[]);;

let LH_MARKED_QUOTIENT = prove
 (`!k:num->A->bool w old e m r cap ctx N J G d h base P g n p x y t.
    lh_watch k w e m r cap ctx N J G d h /\ (!z. p z ==> lh_derives e m r cap z) /\
    p (lh_eq ctx x y t) /\ lh_quot_beta e m r cap p ctx x y t /\
    lh_quot_observers k w e m r cap ctx N G d /\ lh_active_names old e /\ lh_inert_cuts old P /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) [])
    ==> lh_marked_step k w r N J G d h P g n x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d x = lh_eval k w r d y` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_WATCH_VALUE]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. lh_admissible (N:A->bool) (d i) (h i)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_WATCH]); ALL_TAC] THEN
  MATCH_MP_TAC LH_MARKED_LIFT THEN EXISTS_TAC `base:num->A` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN X_GEN_TAC `v:lh_term` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL LH_QUOTIENT_REDEX) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))] THEN
  SUBGOAL_THEN `lh_moving old f` ASSUME_TAC THENL [ASM_MESON_TAC[LH_MOVING_MAJOR]; ALL_TAC] THEN
  MP_TAC(INST [`z:lh_term`,`x:lh_term`;`method1:lh_term`,`m:lh_term`] (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PAINTED_QUOTIENT))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `v1:lh_term` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `v1:lh_term` THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LH_QUOT_TABLE_EQ THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_MESON_TAC[LH_PAINT_VALUE]);;
