let LH_MOVING_UNFOLD = prove
 (`!e exp m r cap p ctx x y t.
    lh_active_names e exp /\ lh_binders ctx /\ lh_unfold exp m r cap p ctx x y t
    ==> lh_moving e x`,
  REWRITE_TAC[LH_UNFOLD] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_MOVING_APPLY; LH_MOVING; LH_TIP; distinctness "lh_term";
                  injectivity "lh_term"] THEN
  ASM_MESON_TAC[LH_NO_LOCAL_DEFINITION; LH_ACTIVE_NAMES]);;

let LH_MOVING_IOTA = prove
 (`!e exp m r cap p ctx x y t.
    lh_active_names e exp /\ lh_iota exp m r cap p ctx x y t
    ==> lh_moving e x`,
  REWRITE_TAC[LH_IOTA] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_MOVING_CALL] THEN ASM_MESON_TAC[LH_ACTIVE_PEER]);;

let LH_MOVING_QUOT = prove
 (`!e exp m r cap p ctx x y t.
    lh_active_names e exp /\ lh_quot_beta exp m r cap p ctx x y t
    ==> lh_moving e x`,
  REWRITE_TAC[LH_QUOT_BETA] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CHOOSE_THEN
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))))) THEN
  REWRITE_TAC[LH_MOVING_APPLY] THEN MATCH_MP_TAC LH_MOVING_MAJOR THEN
  MAP_EVERY EXISTS_TAC [`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`] THEN
  ASM_REWRITE_TAC[]);;

let LH_MOVING_PRINCIPAL = prove
 (`!e exp m r cap p ctx x y t.
    lh_active_names e exp /\ lh_binders ctx /\ lh_principal exp m r cap p ctx x y t
    ==> lh_moving e x`,
  REWRITE_TAC[LH_PRINCIPAL] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_MOVING_UNFOLD];
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PROJ_BETA]);
    ASM_MESON_TAC[LH_MOVING_IOTA];
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_LITERAL]);
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_NUMERIC]) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_MOVING_BINARY];
    ASM_MESON_TAC[LH_MOVING_QUOT]] THEN
  ASM_REWRITE_TAC[LH_MOVING; LH_TIP; distinctness "lh_term"]);;

let LH_MOVING_FRAME = prove
 (`!e exp m r cap p ctx u v a x y t.
    lh_active_names e exp /\ lh_moving e u /\ lh_frame exp m r cap p ctx u v a x y t
    ==> lh_moving e x`,
  REWRITE_TAC[LH_FRAME] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_MOVING_APPLY] THENL
   [REWRITE_TAC[LH_MOVING; LH_TIP; distinctness "lh_term"];
    ASM_MESON_TAC[LH_MOVING_MAJOR];
    ASM_MESON_TAC[LH_MOVING_MAJOR];
    ASM_MESON_TAC[LH_MOVING_BINARY];
    ASM_MESON_TAC[LH_MOVING_BINARY]]);;

(* Keep the full smaller support available in each rule. This induction
   will also apply to the existential residual of a marked expression. *)
let LH_DIRECTED_INDUCT = prove
 (`!exp m r cap ctx R.
    (!p x y t. (!z. p z ==> lh_derives exp m r cap z) /\
       (!u v a. p (lh_wh ctx u v a) ==> R u v a) /\
       lh_directed exp m r cap p ctx x y t ==> R x y t)
    ==> !x y t. lh_derives exp m r cap (lh_wh ctx x y t) ==> R x y t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
    `\z. !u v a. z = lh_wh ctx u v a ==> (R:lh_term->lh_term->lh_term->bool) u v a`]
    LH_DERIVES_INDUCT) THEN
  REWRITE_TAC[SUBSET; IN] THEN BETA_TAC THEN ANTS_TAC THENL
   [REWRITE_TAC[LH_INFER; GSYM ALL_MEM; INTER; IN_ELIM_THM; IN] THEN
    GEN_TAC THEN DISCH_THEN(CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_RULE]) THEN
    REWRITE_TAC[LH_CONTEXT_RULE; LH_GOAL_INJ; LH_GOAL_DISTINCT] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `\z:lh_goal. MEM z ps` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[IN_INTER; IN]; MESON_TAC[]]);;

let LH_MOVING_STEP = prove
 (`!e exp m r cap ctx. lh_active_names e exp /\ lh_binders ctx
    ==> !x y t. lh_derives exp m r cap (lh_wh ctx x y t) ==> lh_moving e x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`ctx:lh_entry list`;
    `\x (y:lh_term) (t:lh_term). lh_moving e x`] LH_DIRECTED_INDUCT) THEN BETA_TAC THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[LH_DIRECTED] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_MOVING_PRINCIPAL]; ASM_MESON_TAC[]; ASM_MESON_TAC[LH_MOVING_FRAME]]);;
