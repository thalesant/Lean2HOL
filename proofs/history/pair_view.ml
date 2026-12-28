let LH_PAIR_PREFIX = prove
 (`!e wide vs b vs0 i us qs.
    let a = EL i vs0 and t = EL b vs in
    lh_register e /\ lh_listed e (lh_owner a) /\
    (b < LENGTH wide ==> lh_listed e (lh_owner t)) /\
    lh_catalogue_prefix e wide vs b =
      lh_sub (lh_feed lh_var qs) (lh_inst (lh_actuals us) (lh_catalogue_call vs0 i))
    ==> b < LENGTH wide /\ lh_owner t = lh_owner a /\
        lh_levels t = MAP (lh_lsub (lh_actuals us)) (lh_levels a) /\
        lh_fixed_args t = MAP (lh_open_many qs o lh_inst (lh_actuals us)) (lh_fixed_args a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_named e (lh_name (lh_owner (EL i vs0)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_NAMED; LH_REGISTER]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:lh_item list`;`wide:lh_family list`;`vs:lh_view list`;`b:num`;
    `lh_name (lh_owner (EL i vs0))`;`MAP (lh_lsub (lh_actuals us)) (lh_levels (EL i vs0))`;
    `MAP (lh_inst (lh_actuals us)) (lh_fixed_args (EL i vs0))`;`lh_feed lh_var qs`]
    LH_NO_PAD_HEAD) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_CATALOGUE_CALL; LH_INST; LH_CALL; LH_APPS_MAP; LH_MAP_LEVELS];
    REWRITE_TAC[LH_CATALOGUE_CALL; LH_CALL_INJECTIVE; GSYM MAP_o; LH_OPEN_MANY] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_REGISTER]]);;

let LH_OWNER_BODY_SCOPE = prove
 (`!c e m r cap fs ps h f.
    lh_check_families e m r cap fs ps h /\ MEM f fs /\ MEM c (lh_ctors f)
    ==> lh_tscope (LENGTH (lh_pars f)) (lh_fields c) /\
        ALL (lh_scope (LENGTH (lh_fields c) + LENGTH (lh_pars f))) (lh_results c)`,
  MATCH_MP_TAC LH_CTOR_INDUCT THEN REWRITE_TAC[LH_CHECK_FAMILIES; GSYM ALL_MEM;
    LH_FIELDS; LH_RESULTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `MEM (f:lh_family) fs`) o
    SPEC `f:lh_family` o GEN_REWRITE_RULE (BINDER_CONV o RAND_CONV)
      [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HEADER_OK]) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `MEM (f:lh_family) fs`) o SPEC `f:lh_family`) THEN
  REWRITE_TAC[LH_CTOR_OK; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o SPEC `lh_con a0 a1 a2 a3`) THEN
  ASM_REWRITE_TAC[LH_CTOR_OK; LET_DEF; LET_END_DEF; LH_HAS] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_EQ_SUPPORT) THEN
  REWRITE_TAC[ALL; LH_SCOPED; LH_CON_TAIL; LH_CLOSE_SCOPE; LH_CALL; LH_APPS_SCOPE; ALL_APPEND] THEN
  ASM_MESON_TAC[LH_ALIGN_ARITY; ALL_MEM]);;

let LH_PAIR_VIEW = prove
 (`!e a pars ps us qs j.
    let f = lh_owner a and c = EL j (lh_ctors (lh_spec a)) in
    let g = lh_special ps (MAP (lh_lsub (lh_actuals us)) (lh_levels a))
               (MAP (lh_open_many qs o lh_inst (lh_actuals us)) (lh_fixed_args a)) f in
    lh_block_sources e /\ lh_listed e f /\ LENGTH qs = LENGTH pars /\
    (lh_original_view (LENGTH us) pars f a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) f) /\
    LENGTH (lh_fixed_args a) = LENGTH (lh_pars f) /\
    j < LENGTH (lh_ctors (lh_spec a))
    ==> j < LENGTH (lh_ctors f) /\ j < LENGTH (lh_ctors g) /\
        lh_binders (lh_fields c) /\ EL j (lh_ctors g) = lh_special_ctor ps us qs c`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `lh_owner a` o GEN_REWRITE_RULE I [LH_BLOCK_SOURCES]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]))) THEN
  SUBGOAL_THEN `j < LENGTH (lh_ctors (lh_owner a))` ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_THEN MP_TAC) THENL
     [REWRITE_TAC[LH_ORIGINAL_VIEW] THEN DISCH_THEN(CHOOSE_THEN(fun th ->
        MP_TAC(AP_TERM `lh_spec` th))) THEN REWRITE_TAC[LH_SPEC] THEN ASM_MESON_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `j < LENGTH (lh_ctors (lh_spec a))` THEN
      ASM_REWRITE_TAC[LH_SPECIAL; LH_CTORS; LENGTH_MAP]]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_binders (lh_fields (EL j (lh_ctors (lh_owner a))))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_FIELD_BINDERS; MEM_EL]; ALL_TAC] THEN
  FIRST_ASSUM(DISJ_CASES_THEN MP_TAC) THENL
   [REWRITE_TAC[LH_ORIGINAL_VIEW] THEN DISCH_THEN(CHOOSE_THEN SUBST1_TAC) THEN
    REWRITE_TAC[LH_OWNER; LH_FIXED_ARGS; LH_LEVELS; LH_SPEC; GSYM (ASSUME
      `LENGTH (qs:lh_term list) = LENGTH (pars:lh_entry list)`); LH_PAIR_ORIGINAL;
      LH_SPECIAL; LH_CTORS; LENGTH_MAP] THEN ASM_SIMP_TAC[EL_MAP];
    DISCH_TAC THEN ASM_SIMP_TAC[LH_SPECIAL; LH_CTORS; LENGTH_MAP; EL_MAP; LH_SPECIAL_BINDERS] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LH_PAIR_CTOR THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LH_OWNER_BODY_SCOPE; MEM_EL]]);;
