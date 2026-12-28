let LH_MOVING_APPS = prove
 (`!xs e t. lh_moving e (lh_apps t xs) <=> lh_moving e t`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_APPS; LH_MOVING_APPLY]);;

let LH_INERT_CUTS = new_definition
 `lh_inert_cuts e P <=> !p n. P p ==> ~lh_moving e (lh_weaken n p)`;;

let LH_TEMPORARY_CUTS = prove
 (`!e fs P. lh_fresh e (lh_names fs) /\
    (!p. P p ==> (?i zs. p = lh_apps (lh_var i) zs) \/
       (?c us zs. p = lh_call c us zs /\ MEM c (MAP lh_name fs)))
    ==> lh_inert_cuts e P`,
  REWRITE_TAC[LH_INERT_CUTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`p:lh_term`;`n:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:lh_term`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[LH_WEAKEN; LH_APPS_RENAME; LH_RENAME; LH_MOVING_APPS] THEN
    REWRITE_TAC[LH_MOVING; LH_TIP] THEN MESON_TAC[];
    ASM_REWRITE_TAC[LH_WEAKEN_CALL; LH_MOVING_CALL] THEN
    ASM_MESON_TAC[LH_FRESH; LH_NAMED; LH_NAMES; MEM_APPEND]]);;

let LH_HISTORY_NEUTRAL = prove
 (`!e m r cap fs ctx P.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared e /\ lh_indexed e /\ lh_binders ctx /\ lh_fresh e (lh_names fs) /\
    (!p. P p ==> (?i zs. p = lh_apps (lh_var i) zs) \/
       (?c us zs. p = lh_call c us zs /\ MEM c (MAP lh_name fs)))
    ==> lh_inert_cuts e P /\
        (!p n xs y t. P p ==>
          ~lh_derives exp m r cap (lh_wh ctx (lh_apps (lh_weaken n p) xs) y t))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_inert_cuts e P` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_TEMPORARY_CUTS THEN EXISTS_TAC `fs:lh_family list` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`APPEND e (lh_permit r (lh_headers m fs))`;
    `m:num`;`r:num->num`;`cap:num`;`ctx:lh_entry list`] LH_MOVING_STEP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LH_TEMPORARY_NAMES]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`lh_apps (lh_weaken n p) xs`;`y:lh_term`;`t:lh_term`]) THEN
  ASM_REWRITE_TAC[LH_MOVING_APPS] THEN ASM_MESON_TAC[LH_INERT_CUTS]);;

let LH_MOVING_PAINT = prove
 (`!e P g n f x t. lh_inert_cuts e P /\ lh_moving e f /\
      lh_painted P g n (lh_apply f x) t
    ==> ?a b. lh_painted P g n f a /\ lh_painted P g n x b /\ t = lh_apply a b`,
  REWRITE_TAC[LH_PAINTED; LH_INERT_CUTS] THEN MESON_TAC[LH_MOVING_APPLY]);;

let LH_MOVING_SPINE = prove
 (`!xs e P g n f t. lh_inert_cuts e P /\ lh_moving e f /\ lh_painted P g n (lh_apps f xs) t
    ==> ?a ys. lh_painted P g n f a /\ ALL2 (lh_painted P g n) xs ys /\ t = lh_apps a ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LH_PAINT_SPINE) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC STRIP_ASSUME_TAC) THEN ASM_MESON_TAC[LH_INERT_CUTS; LH_MOVING_APPS]);;

let LH_MOVING_CONST = prove
 (`!e f us. lh_moving e (lh_const_tm f us) <=> lh_named e f`,
  REWRITE_TAC[LH_MOVING; LH_TIP; distinctness "lh_term"; injectivity "lh_term"] THEN
  MESON_TAC[]);;

let LH_MOVING_ROLE = prove
 (`!e exp k ks. lh_active_names e exp /\ lh_present exp ks /\ MEM k ks
    ==> lh_moving e (lh_sym exp k)`,
  REWRITE_TAC[LH_MOVING_CONST; LH_SYM; LH_ACTIVE_NAMES; LH_PRESENT; GSYM ALL_MEM] THEN MESON_TAC[]);;
