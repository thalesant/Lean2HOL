let LH_MARKED_PROJECTION = prove
 (`!k:num->A->bool w old e m r cap ctx N J G d h base P g n p x y t.
    lh_watch k w e m r cap ctx N J G d h /\ (!z. p z ==> lh_derives e m r cap z) /\
    p (lh_eq ctx x y t) /\ lh_proj_beta e m r cap p ctx x y t /\
    lh_projection_calls k w old e m r cap N J G /\ lh_inert_cuts old P /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) [])
    ==> lh_marked_step k w r N J G d h P g n x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d x = lh_eval k w r d y` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_WATCH_VALUE]; ALL_TAC] THEN
  MATCH_MP_TAC LH_MARKED_LIFT THEN EXISTS_TAC `base:num->A` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PROJ_BETA]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_WATCH]) THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`ctx:lh_entry list`;`p:lh_goal->bool`;`d:num->A`;`f:num`;
    `us:lh_level list`;`a:lh_family`;`c:lh_ctor`;`ps:lh_term list`;`xs:lh_term list`;`out:lh_term`] o
    GEN_REWRITE_RULE I [LH_PROJECTION_CALLS]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBST_ALL_TAC(ASSUME `x = lh_proj_tm f i z`) THEN SUBST_ALL_TAC(ASSUME `y = EL i (xs:lh_term list)`) THEN
  X_GEN_TAC `u:lh_term` THEN GEN_REWRITE_TAC LAND_CONV [LH_PAINTED] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:lh_term` STRIP_ASSUME_TAC) THEN
  SUBST_ALL_TAC(ASSUME `z = lh_call (lh_cname c) us (APPEND ps xs)`) THEN
  MP_TAC(ISPECL [`old:lh_item list`;`P:lh_term->bool`;`g:num`;`n:num`;`lh_cname c`;
      `us:lh_level list`;`APPEND ps (xs:lh_term list)`;`v:lh_term`] LH_PAINTED_CALL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `args:lh_term list` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `qs:lh_term list` (X_CHOOSE_THEN `ys:lh_term list` STRIP_ASSUME_TAC) o
    MATCH_MP LH_SPLIT_PAINT) THEN
  EXISTS_TAC `EL i (ys:lh_term list)` THEN
  SUBST_ALL_TAC(ASSUME `u = lh_proj_tm f i v`) THEN
  MP_TAC(INST [`lh_call (lh_cname c) us (APPEND ps xs)`,`z:lh_term`;`v:lh_term`,`z':lh_term`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PAINT_PROJECT))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC); DISCH_THEN ACCEPT_TAC] THEN
  MP_TAC(INST [`out:lh_term`,`b:lh_term`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PROJECTED_RECORD))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]]);;
