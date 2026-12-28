(* Evaluate the original owner's height through the specialized level
   vector. Even the tail outside the written coordinates agrees. *)
let LH_DISPATCH_HEIGHT = new_definition
 `lh_dispatch_height ns a =
    lh_leval (lh_from_list (MAP (lh_leval (lh_from_list ns)) (lh_levels a)))
      (lh_height (lh_owner a))`;;

let LH_DISPATCH_HEIGHT_AT = prove
 (`!r us levels a.
    ALL2 lh_lequiv levels (MAP (lh_lsub (lh_actuals us)) (lh_levels a))
    ==> lh_dispatch_height (MAP (lh_leval r) us) a =
        lh_leval r (lh_lsub (lh_actuals levels) (lh_height (lh_owner a)))`,
  REWRITE_TAC[LH_DISPATCH_HEIGHT; LH_LEVELS_EQ] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `r:num->num`) THEN
  REWRITE_TAC[GSYM MAP_o; o_DEF; LH_LEVAL_SUB; ETA_AX] THEN
  DISCH_THEN(MP_TAC o AP_TERM `lh_from_list:num list->num->num`) THEN
  REWRITE_TAC[LH_RESOLVE_LEVELS; o_DEF] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let LH_SOLE_ROW = prove
 (`!vs i z j. lh_row_at vs i z j /\ LENGTH (lh_ctors (lh_spec (EL i vs))) = 1 ==>
    j = 0 /\ lh_row_ctor vs z = HD (lh_ctors (lh_spec (EL i vs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ROW_BOUNDS) THEN
  SUBGOAL_THEN `j = 0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_ROW_AT]) THEN
  ASM_REWRITE_TAC[LH_ROW_CTOR; EL]);;

(* These tests refer only to the public registry, group, component
   and numerical tuple. The specialized row itself must be plain. *)
let LH_STRUCTURE_MODE = new_definition
 `lh_structure_mode e vs i ns <=>
   let a = EL i vs in
   LENGTH (lh_ctors (lh_spec a)) = 1 /\ lh_indices (lh_owner a) = [] /\
   0 < lh_dispatch_height ns a /\
   (?m fs nr. MEM (lh_block m fs nr) e /\ MEM (lh_name (lh_owner a)) nr) /\
   (?z. lh_row_at vs i z 0 /\ ALL (\sh. sh = lh_plain) (lh_row_shapes vs z))`;;

let LH_STRUCTURE_MODE_AT = prove
 (`!e vs i z j r us levels.
    lh_row_at vs i z j /\
    ALL2 lh_lequiv levels (MAP (lh_lsub (lh_actuals us)) (lh_levels (EL i vs))) ==>
    (lh_structure_mode e vs i (MAP (lh_leval r) us) <=>
       LENGTH (lh_ctors (lh_spec (EL i vs))) = 1 /\
       lh_indices (lh_owner (EL i vs)) = [] /\
       0 < lh_leval r (lh_lsub (lh_actuals levels) (lh_height (lh_owner (EL i vs)))) /\
       (?m fs nr. MEM (lh_block m fs nr) e /\ MEM (lh_name (lh_owner (EL i vs))) nr) /\
       ALL (\sh. sh = lh_plain) (lh_row_shapes vs z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_STRUCTURE_MODE; LET_DEF; LET_END_DEF] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (SPEC `r:num->num` LH_DISPATCH_HEIGHT_AT)) THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `LENGTH (lh_ctors (lh_spec (EL i vs))) = 1` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `j = 0` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[LH_SOLE_ROW]; ASM_MESON_TAC[LH_ROW_UNIQUE]]);;

let LH_K_MODE_AT = prove
 (`!vs i z j. lh_row_at vs i z j ==>
    ((?c. lh_k_guard vs (EL i vs) c) <=> lh_k_guard vs (EL i vs) (lh_row_ctor vs z))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:lh_ctor`) THEN
  SUBGOAL_THEN `lh_ctors (lh_spec (EL i vs)) = [c]` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_K_GUARD]; ALL_TAC] THEN
  MP_TAC(SPECL [`vs:lh_view list`; `i:num`; `z:num`; `j:num`] LH_SOLE_ROW) THEN
  ASM_REWRITE_TAC[LENGTH; GSYM ONE; HD] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let LH_NOMINAL_SINGLE = prove
 (`!e a m r cap levels f c.
    lh_register e /\ lh_nominal e a /\
    lh_single e m r cap (lh_name (lh_owner a)) levels f c ==>
    f = lh_owner a /\ LENGTH (lh_ctors (lh_spec a)) = 1`,
  REWRITE_TAC[LH_REGISTER; LH_NOMINAL; LH_SINGLE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `f = lh_owner a` ASSUME_TAC THENL
   [SUBGOAL_THEN `lh_listed e f` ASSUME_TAC THENL
     [REWRITE_TAC[LH_LISTED] THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    MP_TAC(AP_TERM `LENGTH:num list->num`
      (ASSUME `MAP lh_cname (lh_ctors (lh_spec a)) = MAP lh_cname (lh_ctors (lh_owner a))`)) THEN
    REWRITE_TAC[LENGTH_MAP] THEN ASM_MESON_TAC[LENGTH; ONE]]);;

let LH_MAJOR_MODE_AT = prove
 (`!e vs i z j m r cap p g us levels qs xs a b carrier.
    let v = EL i vs in
    lh_register e /\ lh_nominal e v /\ lh_row_at vs i z j /\
    ALL2 lh_lequiv levels (MAP (lh_lsub (lh_actuals us)) (lh_levels v)) /\
    lh_major_mode e m r cap p g vs v (lh_row_ctor vs z)
       (lh_row_shapes vs z) levels qs xs a b carrier
    ==> a = b \/ (?c. lh_k_guard vs v c) \/
        lh_structure_mode e vs i (MAP (lh_leval r) us)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`e:lh_item list`; `vs:lh_view list`; `i:num`; `z:num`; `j:num`;
    `r:num->num`; `us:lh_level list`; `levels:lh_level list`] LH_STRUCTURE_MODE_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_MAJOR_MODE]) THEN
  REWRITE_TAC[LH_REBUILD] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THENL
   [ASM_REWRITE_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN
  SUBGOAL_THEN `a' = lh_owner (EL i vs) /\ LENGTH (lh_ctors (lh_spec (EL i vs))) = 1`
     STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_NOMINAL_SINGLE]; ASM_MESON_TAC[]]);;
