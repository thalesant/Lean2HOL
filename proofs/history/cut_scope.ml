(* A lifted substitution cannot remove a dependency on an intervening
   binder. The recovered cut lives in the parameter context. *)
let LH_WEAKEN_CANCEL = prove
 (`!d t. lh_rename (\i. i - d) (lh_weaken d t) = t`,
  REWRITE_TAC[LH_WEAKEN; LH_RENAME_COMPOSE] THEN
  REWRITE_TAC[prove (`!d. (\i. i - d) o (\i. d + i) = I`,
    REWRITE_TAC[FUN_EQ_THM; I_THM; o_THM] THEN ARITH_TAC); LH_RENAME_ID]);;

let LH_DROP_BINDERS = prove
 (`!n t. (!i. lh_uses i t ==> n <= i) ==>
         t = lh_weaken n (lh_rename (\i. i - n) t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_WEAKEN; LH_RENAME_COMPOSE] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM LH_RENAME_ID] THEN
  MATCH_MP_TAC LH_RENAME_AGREE THEN REWRITE_TAC[I_THM; o_THM] THEN
  ASM_MESON_TAC[ARITH_RULE `n <= i ==> i = n + (i - n)`]);;

let LH_CUT_REFLECT = prove
 (`!n s q t b.
    lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_weaken n b
    ==> (!i. lh_uses i t ==> n <= i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `n <= i:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `lh_uses i (lh_sub (ITER n lh_lift s) (lh_inst q t))` MP_TAC THENL
   [REWRITE_TAC[LH_SUB_USES] THEN EXISTS_TAC `i:num` THEN
    ASM_SIMP_TAC[LH_INST; LH_MAP_LEVELS_USES; LH_ITER_LIFT_BOUND; GSYM NOT_LE; LH_USES];
    ASM_REWRITE_TAC[LH_WEAKEN_USES] THEN ASM_MESON_TAC[LE_ADD]]);;

let LH_CUT_SCOPE = prove
 (`!n m s q t b.
    lh_scope (n + m) t /\ lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_weaken n b
    ==> ?p. lh_scope m p /\ t = lh_weaken n p /\ lh_sub s (lh_inst q p) = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `lh_rename (\i. i - n) t` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_CUT_REFLECT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_DROP_BINDERS) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LH_SCOPE_USES; LH_RENAME_USES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_SCOPE_USES]) THEN
    X_GEN_TAC `i:num` THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC `j:num` (ASSUME `!i. lh_uses i t ==> i < n + m`)) THEN
    MP_TAC(SPEC `j:num` (ASSUME `!i. lh_uses i t ==> n <= i`)) THEN
    REWRITE_TAC[ASSUME `lh_uses j t`; GSYM (ASSUME `j - n = i:num`)] THEN ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(AP_TERM `lh_sub (ITER n lh_lift s) o lh_inst q`
       (ASSUME `t = lh_weaken n (lh_rename (\i. i - n) t)`)) THEN
    REWRITE_TAC[o_THM; LH_INST; LH_WEAKEN; LH_RENAME_MAP] THEN
    REWRITE_TAC[GSYM LH_WEAKEN; LH_LIFT_WEAKEN] THEN
    REWRITE_TAC[GSYM LH_INST] THEN DISCH_THEN(MP_TAC o AP_TERM `lh_rename (\i. i - n)`) THEN
    ONCE_REWRITE_TAC[ASSUME `lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_weaken n b`] THEN
    REWRITE_TAC[LH_WEAKEN_CANCEL] THEN MESON_TAC[]]);;

let LH_CUT_INHERITED = prove
 (`!names n s q t b.
    ~lh_from_args names s b /\ lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_weaken n b
    ==> ~lh_absent names (lh_inst q t)`,
  REWRITE_TAC[TAUT `~a /\ b ==> ~c <=> b /\ c ==> a`; LH_FROM_ARGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`n:num`; `lh_inst q t`] THEN
  ASM_REWRITE_TAC[LH_UNDER_WEAKEN; LH_UNDER_ROOT]);;

let LH_CUT_REJECT_BOUND = prove
 (`!n s q t b.
    ~(lh_sub (ITER (SUC n) lh_lift s) (lh_inst q (lh_apply t (lh_var n))) =
      lh_weaken (SUC n) b)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `n:num` o MATCH_MP LH_CUT_REFLECT) THEN
  REWRITE_TAC[LH_USES] THEN ARITH_TAC);;

let LH_LOWER_SCOPED = prove
 (`!n m t. lh_scope (n + m) t /\ (!i. lh_uses i t ==> n <= i)
           ==> ?p. lh_scope m p /\ t = lh_weaken n p`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o MATCH_MP LH_DROP_BINDERS)) THEN
  DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
  REWRITE_TAC[LH_SCOPE_USES; LH_WEAKEN_USES] THEN
  MESON_TAC[LT_ADD_LCANCEL]);;
