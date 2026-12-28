let LH_SUPPLIED_LEVELS = prove
 (`!vs us r lvs. ALL2 lh_lequiv vs (MAP (lh_lsub (lh_actuals us)) lvs) ==>
    LENGTH vs = LENGTH lvs /\
    MAP (lh_leval r) vs = MAP (lh_leval (lh_leval r o lh_actuals us)) lvs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`lvs:lh_level list`,`lvs:lh_level list`) THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL2; MAP; LENGTH; CONS_11; SUC_INJ; LH_LEQUIV; LH_LEVAL_SUB] THEN
  ASM_MESON_TAC[]);;

let LH_SUPPLIED_SPECIAL = prove
 (`!k:num->A->bool y public f j n r cap d us xs ys t rho u ps ls args.
    let ev = lh_eval k y r d and a = EL j (lh_ctors f) in
    let c = lh_special_ctor ps ls args a in
    ~MEM lh_templates public /\ lh_keeps_ctor k y public f j /\
    lh_supplied_prefix k y public n r cap d (lh_cname c) us (APPEND xs ys) t /\
    LENGTH args = LENGTH (lh_pars f) /\ LENGTH ys = LENGTH (lh_fields c) /\
    LENGTH us = LENGTH ls /\ MAP (lh_leval r) us = MAP (lh_leval rho) ls /\
    MAP ev xs = MAP (lh_eval k y rho u) args
    ==> ?ix. SND (lh_ctor_meaning k y rho u c) ix (MAP ev ys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (xs:lh_term list) = LENGTH (args:lh_term list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_MAP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`public:lh_item list`;
    `f:lh_family`;`j:num`;`n:num`;`r:num->num`;`cap:num`;`d:num->A`;`us:lh_level list`;
    `xs:lh_term list`;`ys:lh_term list`;`t:lh_term`;`lh_leval rho o lh_actuals ls`;
    `lh_eval (k:num->A->bool) y rho u o lh_feed lh_var args`] LH_SUPPLIED_MEANING) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_SPECIAL_CTOR; LH_CNAME; LH_FIELDS; LET_DEF; LET_END_DEF;
      LH_TOPEN; LH_TSUB_LENGTH; LH_TINST; LH_TMAP; LENGTH_MAP]) THEN
    ASM_REWRITE_TAC[LH_ARGUMENT_KEY] THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`rho:num->num`;`u:num->A`;
      `args:lh_term list`;`MAP (lh_eval (k:num->A->bool) y rho u) args`;`d:num->A`] LH_PREFIX_STACK) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_SIMP_TAC[LH_SPECIAL_MEANING] THEN ASM_MESON_TAC[]]);;

let LH_SUPPLIED_VIEW = prove
 (`!k:num->A->bool y public n r cap d us ps xs vs' qs t a m pars j.
    let ev = lh_eval k y r d and rho = lh_leval r o lh_actuals us in
    let u = lh_row_values d (MAP ev ps) and f = lh_owner a in
    let c = EL j (lh_ctors (lh_spec a)) in
    ~MEM lh_templates public /\ lh_keeps_ctor k y public f j /\
    (lh_original_view m pars f a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) f) /\
    j < LENGTH (lh_ctors f) /\ LENGTH ps = LENGTH pars /\
    LENGTH (lh_fixed_args a) = LENGTH (lh_pars f) /\
    ALL2 lh_lequiv vs' (MAP (lh_lsub (lh_actuals us)) (lh_levels a)) /\
    MAP ev qs = MAP ev (MAP (lh_open_many ps o lh_inst (lh_actuals us)) (lh_fixed_args a)) /\
    LENGTH xs = LENGTH (lh_fields c) /\
    lh_supplied_prefix k y public n r cap d (lh_cname c) vs' (APPEND qs xs) t
    ==> ?ix. SND (lh_ctor_meaning k y rho u c) ix (MAP ev xs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OPENED_VECTOR] THEN
  REPEAT GEN_TAC THEN ABBREV_TAC `f = lh_owner a` THEN
  ABBREV_TAC `rho = lh_leval r o lh_actuals us` THEN
  ABBREV_TAC `u = lh_row_values d (MAP (lh_eval (k:num->A->bool) y r d) ps)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`vs':lh_level list`;`us:lh_level list`;`r:num->num`;`lh_levels a`] LH_SUPPLIED_LEVELS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  EXPAND_TAC "rho" THEN DISCH_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 (CHOOSE_THEN SUBST_ALL_TAC o GEN_REWRITE_RULE I [LH_ORIGINAL_VIEW])
    ASSUME_TAC) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_LEVELS; LH_SPEC; LH_FIXED_ARGS; LH_FORMAL_KEY;
       REWRITE_RULE[LENGTH_LIST_OF_SEQ] (AP_TERM `LENGTH:lh_level list->num`
        (SPEC `m:num` LH_FORMALS)); LH_VARS; LENGTH_REVERSE; LENGTH_LIST_OF_SEQ]) THEN
    REWRITE_TAC[LH_SPEC] THEN
    SUBGOAL_THEN `MAP (lh_eval (k:num->A->bool) y r d) qs = MAP (lh_eval k y r d) ps`
      ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`lh_leval r o lh_actuals us`;
       `d:num->A`;`MAP (lh_eval (k:num->A->bool) y r d) ps`;`[]:A list`] LH_STACK_VARS) THEN
      REWRITE_TAC[APPEND_NIL; LENGTH; LENGTH_MAP; LH_VARS] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`public:lh_item list`;
      `f:lh_family`;`j:num`;`n:num`;`r:num->num`;`cap:num`;`d:num->A`;`vs':lh_level list`;
      `qs:lh_term list`;`xs:lh_term list`;`t:lh_term`;`lh_leval r o lh_actuals us`;`u:num->A`]
      LH_SUPPLIED_MEANING) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [EXPAND_TAC "u" THEN ASM_MESON_TAC[LENGTH_MAP]; MESON_TAC[]];
    ASM_SIMP_TAC[LH_SPECIAL; LH_CTORS; EL_MAP] THEN
    RULE_ASSUM_TAC(SIMP_RULE[ASSUME `lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) f`; LH_SPECIAL; LH_CTORS; EL_MAP; ASSUME `j < LENGTH (lh_ctors f)`]) THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SUPPLIED_SPECIAL) THEN
    MAP_EVERY EXISTS_TAC [`public:lh_item list`;`n:num`;`cap:num`;`vs':lh_level list`;
      `qs:lh_term list`;`t:lh_term`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let LH_SUPPLIED_RESULT = prove
 (`!k:num->A->bool y r d us ps xs js c.
    let ev = lh_eval k y r d and rho = lh_leval r o lh_actuals us in
    let u = lh_row_values d (MAP ev ps) in
    (?ix. SND (lh_ctor_meaning k y rho u c) ix (MAP ev xs)) /\
    MAP ev js = MAP ev (MAP (lh_open_many (APPEND ps xs) o lh_inst (lh_actuals us)) (lh_results c))
    ==> SND (lh_ctor_meaning k y rho u c) (MAP ev js) (MAP ev xs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OPENED_VECTOR;
    MAP_APPEND; LH_STACK_APPEND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[LH_MEANING_STACK]);;
