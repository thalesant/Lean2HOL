let LH_MARKED_PRINCIPALS = new_definition
 `lh_marked_principals (k:num->A->bool) w exp m r cap N J G ps base P g <=>
    !ctx d h p x y t.
       lh_paint_frame k w r N ps base ctx d h /\
       (!z. p z ==> lh_derives exp m r cap z) /\
       p (lh_eq ctx x y t) /\ lh_principal exp m r cap p ctx x y t
       ==> lh_marked_step k w r N J G d h P g (LENGTH ctx - LENGTH ps) x y`;;

let LH_MARKED_DIRECTED = prove
 (`!k:num->A->bool w exp m r cap N J G ps base P g e ctx d h.
    lh_active_names e exp /\ lh_inert_cuts e P /\
    lh_marked_principals k w exp m r cap N J G ps base P g /\
    lh_paint_frame k w r N ps base ctx d h
    ==> !x y t. lh_derives exp m r cap (lh_wh ctx x y t)
        ==> lh_marked_step k w r N J G d h P g (LENGTH ctx - LENGTH ps) x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`ctx:lh_entry list`;
    `\x y (t:lh_term). lh_marked_step (k:num->A->bool) w r N J G d h P g
                       (LENGTH (ctx:lh_entry list) - LENGTH (ps:lh_entry list)) x y`]
    LH_DIRECTED_INDUCT) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[LH_DIRECTED] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_MARKED_PRINCIPALS];
    ASM_MESON_TAC[];
    MATCH_MP_TAC LH_MARKED_STEP_FRAME THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`exp:lh_item list`;`m:num`;`cap:num`;`p:lh_goal->bool`;
      `ctx:lh_entry list`;`u:lh_term`;`v:lh_term`;`a:lh_term`;`t:lh_term`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPEC_ALL LH_MOVING_STEP) THEN ANTS_TAC THENL
       [ASM_MESON_TAC[LH_PAINT_FRAME]; ASM_MESON_TAC[]];
      ASM_MESON_TAC[]]]);;

let LH_RESIDUAL_PATH = prove
 (`!k:num->A->bool w exp m r cap N J G ps base P g e.
    lh_active_names e exp /\ lh_inert_cuts e P /\
    lh_marked_principals k w exp m r cap N J G ps base P g
    ==> lh_residual_steps k w exp m r cap N J G ps base P g`,
  REWRITE_TAC[LH_RESIDUAL_STEPS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL LH_MARKED_DIRECTED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:lh_term`;`b:lh_term`;`c:lh_term`]) THEN
  ASM_REWRITE_TAC[LH_MARKED_STEP; LH_DECORATED; PAIR_EQ] THEN
  DISCH_THEN(MP_TAC o SPEC `t:lh_term`) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
