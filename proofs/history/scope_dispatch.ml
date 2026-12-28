let LH_SCOPE_DISPATCH = prove
 (`!k:num->A->bool w old e m r cap N J G ps base P g.
    lh_inert_cuts old P /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    lh_active_names old e /\ lh_projection_calls k w old e m r cap N J G /\
    (!ctx d. lh_fits k w r ctx d ==> lh_quot_observers k w e m r cap ctx N G d) /\
    (!ctx d h. lh_paint_frame k w r N ps base ctx d h ==> lh_watch k w e m r cap ctx N J G d h) /\
    (!ctx d h p x y t. lh_paint_frame k w r N ps base ctx d h /\
        (!z. p z ==> lh_derives e m r cap z) /\ p (lh_eq ctx x y t) /\ lh_iota e m r cap p ctx x y t
        ==> lh_marked_step k w r N J G d h P g (LENGTH ctx - LENGTH ps) x y)
    ==> lh_dispatch_steps k w e m r cap N J G ps base P g`,
  REWRITE_TAC[LH_DISPATCH_STEPS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(ASSUME_TAC o C MATCH_MP th o
    ISPECL [`ctx:lh_entry list`;`d:num->A`;`h:num->A lh_note->bool`])) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PAINT_FRAME]) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN STRIP_ASSUME_TAC)) THENL
   [MATCH_MP_TAC LH_MARKED_PROJECTION;
    FIRST_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`p:lh_goal->bool`;`t:lh_term`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LH_MARKED_QUOTIENT] THEN
  MAP_EVERY EXISTS_TAC [`old:lh_item list`;`e:lh_item list`;`m:num`;`cap:num`;`ctx:lh_entry list`;
    `base:num->A`;`p:lh_goal->bool`;`t:lh_term`] THEN ASM_SIMP_TAC[]);;
