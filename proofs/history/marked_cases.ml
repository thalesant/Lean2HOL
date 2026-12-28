let LH_MARKED_NUMERIC = prove
 (`!k:num->A->bool w exp m r cap ctx N J G d h base P g n p x y t.
    lh_watch k w exp m r cap ctx N J G d h /\ (!z. p z ==> lh_derives exp m r cap z) /\
    p (lh_eq ctx x y t) /\ lh_numeric exp p ctx x y t /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) [])
    ==> lh_marked_step k w r N J G d h P g n x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_MARKED_MASK THEN
  EXISTS_TAC `base:num->A` THEN FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_WATCH]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[LH_WATCH_VALUE]; ASM_MESON_TAC[]]);;

let LH_MARKED_LITERAL = prove
 (`!k:num->A->bool w exp m r cap ctx N J G d h P g n p x y t.
    lh_watch k w exp m r cap ctx N J G d h /\ (!z. p z ==> lh_derives exp m r cap z) /\
    p (lh_eq ctx x y t) /\ lh_principal exp m r cap p ctx x y t /\ lh_literal exp x y t
    ==> lh_marked_step k w r N J G d h P g n x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_MARKED_FIXED THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_LITERAL]) THEN
    ASM_REWRITE_TAC[LH_PAINTED];
    ASM_MESON_TAC[LH_WATCH_VALUE]; ASM_MESON_TAC[LH_PRINCIPAL_NOTES]]);;

(* Only dispatch instructions need additional equations at marked
   arguments. Empty and nonempty choices of notes use the same law. *)
let LH_DISPATCH_STEPS = new_definition
 `lh_dispatch_steps (k:num->A->bool) w exp m r cap N J G ps base P g <=>
    !ctx d h p x y t.
       lh_paint_frame k w r N ps base ctx d h /\
       (!z. p z ==> lh_derives exp m r cap z) /\
       p (lh_eq ctx x y t) /\
       (lh_proj_beta exp m r cap p ctx x y t \/ lh_iota exp m r cap p ctx x y t \/
        (lh_has p ctx x t /\ lh_has p ctx y t /\ lh_quot_beta exp m r cap p ctx x y t))
       ==> lh_marked_step k w r N J G d h P g (LENGTH ctx - LENGTH ps) x y`;;

let LH_MARKED_CASES = prove
 (`!k:num->A->bool w exp m r cap N J G ps base P g e.
    lh_inert_cuts e P /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    (!ctx d h. lh_paint_frame k w r N ps base ctx d h
       ==> lh_watch k w exp m r cap ctx N J G d h) /\
    lh_dispatch_steps k w exp m r cap N J G ps base P g
    ==> lh_marked_principals k w exp m r cap N J G ps base P g`,
  REWRITE_TAC[LH_MARKED_PRINCIPALS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_watch (k:num->A->bool) w exp m r cap ctx N J G d h` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PAINT_FRAME]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PRINCIPAL]) THENL
   [MATCH_MP_TAC LH_MARKED_UNFOLD THEN
    MAP_EVERY EXISTS_TAC [`exp:lh_item list`;`m:num`;`cap:num`;`ctx:lh_entry list`;
      `base:num->A`;`e:lh_item list`;`p:lh_goal->bool`;`t:lh_term`] THEN ASM_REWRITE_TAC[];
    ALL_TAC; ALL_TAC;
    ASM_MESON_TAC[LH_MARKED_LITERAL];
    MATCH_MP_TAC LH_MARKED_NUMERIC THEN
    MAP_EVERY EXISTS_TAC [`exp:lh_item list`;`m:num`;`cap:num`;`ctx:lh_entry list`;
      `base:num->A`;`p:lh_goal->bool`;`t:lh_term`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ctx:lh_entry list`;`d:num->A`;`h:num->A lh_note->bool`;
    `p:lh_goal->bool`;`x:lh_term`;`y:lh_term`;`t:lh_term`] o GEN_REWRITE_RULE I [LH_DISPATCH_STEPS]) THEN
  ASM_REWRITE_TAC[]);;

let LH_TEMPORARY_STEPS = prove
 (`!k:num->A->bool w e m r cap N J G fs ps base P g.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared e /\ lh_indexed e /\ lh_fresh e (lh_names fs) /\
    (!p. P p ==> (?i zs. p = lh_apps (lh_var i) zs) \/
       (?c us zs. p = lh_call c us zs /\ MEM c (MAP lh_name fs))) /\
    (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    (!ctx d h. lh_paint_frame k w r N ps base ctx d h
       ==> lh_watch k w exp m r cap ctx N J G d h) /\
    lh_dispatch_steps k w exp m r cap N J G ps base P g
    ==> lh_residual_steps k w exp m r cap N J G ps base P g`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_inert_cuts e P` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_TEMPORARY_CUTS THEN EXISTS_TAC `fs:lh_family list` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LH_RESIDUAL_PATH THEN EXISTS_TAC `e:lh_item list` THEN
    ASM_SIMP_TAC[LH_TEMPORARY_NAMES] THEN MATCH_MP_TAC LH_MARKED_CASES THEN
    EXISTS_TAC `e:lh_item list` THEN ASM_REWRITE_TAC[]]);;
