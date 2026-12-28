let LH_SUPPLY_LAYOUT = prove
 (`!e m b cap fs ps h ks hits wide vs a public.
    lh_check_families e m b cap fs ps h /\
    lh_expansion e m b cap fs ps h ks hits wide vs /\
    MEM a vs /\ lh_includes e public /\ MEM (lh_block m fs (lh_nonrec fs vs)) public
    ==> lh_listed public (lh_owner a) /\ lh_q1 b h (lh_spec a) /\
        (lh_original_view m ps (lh_owner a) a \/
         lh_spec a = lh_special ps (lh_levels a) (lh_fixed_args a) (lh_owner a)) /\
        LENGTH (lh_fixed_args a) = LENGTH (lh_pars (lh_owner a)) /\
        ALL (lh_scope (LENGTH ps)) (lh_fixed_args a)`,
  REWRITE_TAC[LH_EXPANSION; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `MEM (a:lh_view) vs` THEN ASM_REWRITE_TAC[MEM_APPEND] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (MP_TAC o GEN_REWRITE_RULE I [LH_MEM_FLAT])) THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_PAIR_RIGHT o C CONJ (ASSUME `MEM (a:lh_view) orig`)) THEN
    REWRITE_TAC[LH_ORIGINAL_VIEW] THEN DISCH_THEN(X_CHOOSE_THEN `f:lh_family`
      (CONJUNCTS_THEN2 ASSUME_TAC (CHOOSE_THEN SUBST1_TAC))) THEN
    REWRITE_TAC[LH_OWNER; LH_FIXED_ARGS; LH_ORIGINAL_VIEW; LH_SPEC] THEN
    SUBGOAL_THEN `LENGTH (ps:lh_entry list) = LENGTH (lh_pars f)` ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]) THEN
      ASM_MESON_TAC[LH_ALIGN_ARITY; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HEADER_OK]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[LH_LISTED];
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]) THEN
      ASM_MESON_TAC[LH_Q1; LH_LEQUIV; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HEADER_OK];
      MESON_TAC[];
      REWRITE_TAC[LH_VARS; LENGTH_REVERSE; LENGTH_LIST_OF_SEQ] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[REWRITE_RULE[ADD_CLAUSES] (SPEC `0` (SPEC `LENGTH (ps:lh_entry list)` LH_VARS_SCOPE))]];
    REWRITE_TAC[I_THM] THEN DISCH_THEN(X_CHOOSE_THEN `vs':lh_view list` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LH_PAIR_RIGHT o C CONJ (ASSUME `MEM (vs':lh_view list) copies`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `key:lh_instance` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `key:lh_instance` (cases "lh_instance")) THEN
    DISCH_THEN(X_CHOOSE_THEN `gs:lh_family list` (X_CHOOSE_THEN `us:lh_level list`
      (X_CHOOSE_THEN `qs:lh_term list` SUBST_ALL_TAC))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_COPY_VIEW]) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LH_PAIR_RIGHT o C CONJ (ASSUME `MEM (a:lh_view) vs'`)) THEN
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:lh_family` (CONJUNCTS_THEN2 ASSUME_TAC
      (CHOOSE_THEN SUBST1_TAC))) THEN REWRITE_TAC[LH_OWNER; LH_FIXED_ARGS; LH_SPEC; LH_LEVELS] THEN
    FIRST_ASSUM(MP_TAC o SPEC `lh_nested gs us qs` o GEN_REWRITE_RULE I [GSYM ALL_MEM]) THEN
    ASM_REWRITE_TAC[LH_COPY_GUARDS; LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `MEM (f:lh_family) gs`) o SPEC `f:lh_family`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[LH_LISTED; LH_INCLUDES]; FIRST_ASSUM ACCEPT_TAC;
      ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_K52];
      FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] LH_COPY_LEVELS)) THEN
      DISCH_THEN(MP_TAC o SPEC `b:num->num`) THEN REWRITE_TAC[GSYM ALL_MEM; LH_SCOPED] THEN MESON_TAC[]]]);;

let LH_SUPPLIED_BASE = prove
 (`!k:num->A->bool y public n r cap u us ps xs vs' qs t a m pars j js start.
    let ev = lh_eval k y r u and rho = lh_leval r o lh_actuals us in
    let d = lh_row_values start (MAP ev ps) and f = lh_owner a in
    let c = EL j (lh_ctors (lh_spec a)) in
    ~MEM lh_templates public /\ lh_keeps_ctor k y public f j /\
    (lh_original_view m pars f a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) f) /\
    j < LENGTH (lh_ctors f) /\ LENGTH ps = LENGTH pars /\
    LENGTH (lh_fixed_args a) = LENGTH (lh_pars f) /\
    ALL (lh_scope (LENGTH pars)) (lh_fixed_args a) /\
    ALL2 lh_lequiv vs' (MAP (lh_lsub (lh_actuals us)) (lh_levels a)) /\
    MAP ev qs = MAP ev (MAP (lh_open_many ps o lh_inst (lh_actuals us)) (lh_fixed_args a)) /\
    LENGTH xs = LENGTH (lh_fields c) /\
    lh_supplied_prefix k y public n r cap u (lh_cname c) vs' (APPEND qs xs) t /\
    MAP ev js = MAP ev (MAP (lh_open_many (APPEND ps xs) o lh_inst (lh_actuals us)) (lh_results c))
    ==> MAP (lh_leval r) vs' = MAP (lh_leval rho) (lh_levels a) /\
        MAP ev qs = MAP (lh_eval k y rho d) (lh_fixed_args a) /\
        SND (lh_ctor_meaning k y rho d c) (MAP ev js) (MAP ev xs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let k = `k:num->A->bool` and y = `y:lh_symbol->A list->A` and r = `r:num->num`
  and u = `u:num->A` and us = `us:lh_level list` and ps = `ps:lh_term list`
  and xs = `xs:lh_term list` and vs' = `vs':lh_level list` and a = `a:lh_view` in
  let first = [k;y;`public:lh_item list`;`n:num`;r;`cap:num`] in
  MP_TAC(ISPECL (first @ [u;us;ps;xs;vs';`qs:lh_term list`;`t:lh_term`;a;
    `m:num`;`pars:lh_entry list`;`j:num`]) LH_SUPPLIED_VIEW) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [k;y;r;u;us;ps;xs;`js:lh_term list`;`EL j (lh_ctors (lh_spec a))`]
    LH_SUPPLIED_RESULT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [vs';us;r;`lh_levels a`] LH_SUPPLIED_LEVELS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `b:lh_term` STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SUPPLIED_PREFIX]) THEN
  MP_TAC(ISPECL (first @ [vs';`b:lh_term`;a;`m:num`;`pars:lh_entry list`;`j:num`;
    `lh_leval r o lh_actuals us`;`lh_row_values u (MAP (lh_eval (k:num->A->bool) y r u) ps)`;
    `lh_row_values start (MAP (lh_eval (k:num->A->bool) y r u) ps)`]) LH_VIEW_STACK) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SIMP_TAC[LH_ROW_VALUES; LENGTH_MAP];
    STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OPENED_VECTOR]) THEN
    ASM_MESON_TAC[]]);;
