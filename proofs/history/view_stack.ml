let LH_KEPT_STACK = prove
 (`!k:num->A->bool y public f j n r cap us t rho x d.
    let c = EL j (lh_ctors f) in
    ~MEM lh_templates public /\ lh_keeps_ctor k y public f j /\
    lh_decl public n r cap (lh_cname c) us t /\
    list_of_seq rho (LENGTH us) = MAP (lh_leval r) us /\
    (!i. i < LENGTH (lh_pars f) ==> x i = d i)
    ==> lh_binders (lh_fields c) /\
        lh_ctor_meaning k y rho x c = lh_ctor_meaning k y rho d c`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`public:lh_item list`;
    `f:lh_family`;`j:num`;`n:num`;`r:num->num`;`cap:num`;`us:lh_level list`;`t:lh_term`]
    LH_KEPT_CALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:lh_symbol->A list->A`
    (X_CHOOSE_THEN `v:lh_symbol->A list->A` (X_CHOOSE_THEN `e:lh_item list`
      (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `b:num->num` (X_CHOOSE_THEN `limit:num`
        STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_BINDERS; ALL_APPEND] o
    MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_ACCESS)) THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[LH_BINDERS; LH_FIELDS]; ALL_TAC] THEN
  let at a = MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`b:num->num`;`limit:num`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`f:lh_family`;`j:num`;
    `c:num`;`qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`;
    `rho:num->num`;a;`d:num->A`] LH_SITE_MEANING) in
  at `x:num->A` THEN at `d:num->A` THEN ASM_MESON_TAC[]);;

let LH_FIXED_STACK = prove
 (`!k:num->A->bool y rho x d ps args.
    ALL (lh_scope (LENGTH (ps:lh_entry list))) args /\
    (!i. i < LENGTH ps ==> x i = d i)
    ==> MAP (lh_eval k y rho x) args = MAP (lh_eval k y rho d) args`,
  REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MAP_EQ THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_EVAL_FREE THEN
  ASM_MESON_TAC[LH_SCOPE_USES]);;

let LH_VIEW_STACK = prove
 (`!k:num->A->bool y public n r cap vs' t a m pars j rho x d.
    let f = lh_owner a in
    let c = EL j (lh_ctors (lh_spec a)) in
    ~MEM lh_templates public /\ lh_keeps_ctor k y public f j /\
    lh_decl public n r cap (lh_cname c) vs' t /\
    (lh_original_view m pars f a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) f) /\
    j < LENGTH (lh_ctors f) /\ LENGTH (lh_fixed_args a) = LENGTH (lh_pars f) /\
    ALL (lh_scope (LENGTH pars)) (lh_fixed_args a) /\
    LENGTH vs' = LENGTH (lh_levels a) /\ MAP (lh_leval r) vs' = MAP (lh_leval rho) (lh_levels a) /\
    (!i. i < LENGTH pars ==> x i = d i)
    ==> MAP (lh_eval k y rho x) (lh_fixed_args a) = MAP (lh_eval k y rho d) (lh_fixed_args a) /\
        lh_ctor_meaning k y rho x c = lh_ctor_meaning k y rho d c`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN ABBREV_TAC `f = lh_owner a` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`rho:num->num`;`x:num->A`;`d:num->A`;
    `pars:lh_entry list`;`lh_fixed_args a`] LH_FIXED_STACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  let site rho x d = MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;
    `public:lh_item list`;`f:lh_family`;`j:num`;`n:num`;`r:num->num`;`cap:num`;
    `vs':lh_level list`;`t:lh_term`;rho;x;d] LH_KEPT_STACK) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] in
  DISCH_THEN(DISJ_CASES_THEN2 (CHOOSE_THEN SUBST_ALL_TAC o GEN_REWRITE_RULE I [LH_ORIGINAL_VIEW])
    ASSUME_TAC) THENL
   [site `rho:num->num` `x:num->A` `d:num->A` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_LEVELS; LH_SPEC; LH_FIXED_ARGS; LH_FORMAL_KEY;
      REWRITE_RULE[LENGTH_LIST_OF_SEQ] (AP_TERM `LENGTH:lh_level list->num` (SPEC `m:num` LH_FORMALS));
      LH_VARS; LENGTH_REVERSE; LENGTH_LIST_OF_SEQ]) THEN
    REWRITE_TAC[LH_SPEC] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[LH_SPECIAL; LH_CTORS; EL_MAP] THEN
    site `lh_leval rho o lh_actuals (lh_levels a)`
      `lh_eval (k:num->A->bool) y rho x o lh_feed lh_var (lh_fixed_args a)`
      `lh_eval (k:num->A->bool) y rho d o lh_feed lh_var (lh_fixed_args a)` THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(SIMP_RULE[ASSUME `lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) f`;
        LH_SPECIAL; LH_CTORS; EL_MAP; ASSUME `j < LENGTH (lh_ctors f)`; LH_SPECIAL_CTOR;
        LET_DEF; LET_END_DEF; LH_CNAME]) THEN
      ASM_REWRITE_TAC[LH_ARGUMENT_KEY] THEN ASM_MESON_TAC[LH_PACK_FEED];
      STRIP_TAC THEN ASM_SIMP_TAC[LH_SPECIAL_MEANING]]]);;
