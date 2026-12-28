(* Changing the tail of the stack preserves even the initial domains.
   This argument works at arbitrary level assignments. *)
let LH_STACK_PARALLEL = prove
 (`!ds k:num->A->bool w r d u l js.
    lh_binders ds /\ lh_tscope l ds /\ ALL (lh_scope (LENGTH ds + l)) js /\
    (!i. i < l ==> d i = u i)
    ==> lh_parallel k w r d ds w r u ds
          (\y. MAP (lh_eval k w r y) js) (\y. MAP (lh_eval k w r y) js)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PARALLEL; LH_BINDERS; ALL; LH_TSCOPE;
    LENGTH; ADD_CLAUSES] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_EVAL_FREE THEN ASM_MESON_TAC[LH_SCOPE_USES; ALL_MEM];
    ASM_REWRITE_TAC[LH_ENTRY_INJ; CONS_11] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `h = lh_assume a`; LH_ENTRY_SCOPE]) THEN
    MAP_EVERY EXISTS_TAC [`a:lh_term`;`a:lh_term`;`t:lh_entry list`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LH_EVAL_FREE THEN ASM_MESON_TAC[LH_SCOPE_USES];
      GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
        `r:num->num`;`lh_push (x:A) d`;`lh_push (x:A) u`;`SUC l`;`js:lh_term list`]) THEN
      ASM_REWRITE_TAC[LH_BINDERS; ADD_CLAUSES] THEN INDUCT_TAC THEN ASM_SIMP_TAC[LH_PUSH; LT_SUC]]]);;

let LH_OWNER_STACK = prove
 (`!k:num->A->bool y r e f j d u.
    lh_block_sources e /\ lh_listed e f /\ j < LENGTH (lh_ctors f) /\
    (!i. i < LENGTH (lh_pars f) ==> d i = u i)
    ==> lh_ctor_meaning k y r d (EL j (lh_ctors f)) = lh_ctor_meaning k y r u (EL j (lh_ctors f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_PARALLEL_MEANING THEN
  MATCH_MP_TAC LH_STACK_PARALLEL THEN EXISTS_TAC `LENGTH (lh_pars f)` THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:lh_family` o GEN_REWRITE_RULE I [LH_BLOCK_SOURCES]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ASM_MESON_TAC[MEM_EL; LH_FIELD_BINDERS; LH_OWNER_BODY_SCOPE]);;

let LH_VIEW_TAIL = prove
 (`!k:num->A->bool y r e a m pars j d u.
    let f = lh_owner a and c = EL j (lh_ctors (lh_spec a)) in
    lh_block_sources e /\ lh_listed e f /\
    (lh_original_view m pars f a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) f) /\
    LENGTH (lh_fixed_args a) = LENGTH (lh_pars f) /\
    ALL (lh_scope (LENGTH pars)) (lh_fixed_args a) /\
    j < LENGTH (lh_ctors f) /\ (!i. i < LENGTH pars ==> d i = u i)
    ==> lh_ctor_meaning k y r d c = lh_ctor_meaning k y r u c`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(DISJ_CASES_THEN MP_TAC) THENL
   [REWRITE_TAC[LH_ORIGINAL_VIEW] THEN DISCH_THEN(CHOOSE_THEN(fun th ->
      ASSUME_TAC(REWRITE_RULE[LH_SPEC] (AP_TERM `lh_spec` th)) THEN
      ASSUME_TAC(REWRITE_RULE[LH_FIXED_ARGS; LH_VARS; LENGTH_REVERSE; LENGTH_LIST_OF_SEQ]
        (AP_TERM `\v. LENGTH (lh_fixed_args v)` th)))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_OWNER_STACK THEN EXISTS_TAC `e:lh_item list` THEN
    ASM_MESON_TAC[];
    DISCH_TAC THEN SUBGOAL_THEN `lh_binders (lh_fields (EL j (lh_ctors (lh_owner a))))`
     ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `lh_owner a` o GEN_REWRITE_RULE I [LH_BLOCK_SOURCES]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
      ASM_MESON_TAC[MEM_EL; LH_FIELD_BINDERS]; ALL_TAC] THEN
    ASM_SIMP_TAC[LH_SPECIAL; LH_CTORS; EL_MAP; LH_SPECIAL_MEANING] THEN
    MATCH_MP_TAC LH_OWNER_STACK THEN EXISTS_TAC `e:lh_item list` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM (ASSUME `LENGTH (lh_fixed_args a) = LENGTH (lh_pars (lh_owner a))`)] THEN
    MATCH_MP_TAC LH_PACK_FEED THEN MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_EVAL_FREE THEN ASM_MESON_TAC[ALL_MEM; LH_SCOPE_USES]]);;
