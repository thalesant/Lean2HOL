let LH_FIELDS_CLOSED = prove
 (`!ds s r t.
    lh_reads s r (lh_close ds t)
    ==> lh_reads s r t /\ lh_reads s r (lh_close ds (lh_sort_tm lh_zero))`,
  REWRITE_TAC[LH_CLOSE] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; LH_READS] THEN
  MP_TAC(ISPEC `h:lh_entry` (cases "lh_entry")) THEN
  DISCH_THEN(DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[LH_BIND; LH_READS] THEN ASM_MESON_TAC[]);;

let LH_FIELDS_LEVELS = prove
 (`!ds m t. lh_uscope m (lh_close ds t)
    ==> lh_uscope m (lh_close ds (lh_sort_tm lh_zero))`,
  REWRITE_TAC[LH_CLOSE; LH_USCOPE] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; LH_PARAMS; LH_LVARS; NOT_IN_EMPTY] THEN
  MP_TAC(ISPEC `h:lh_entry` (cases "lh_entry")) THEN
  DISCH_THEN(DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[LH_BIND; LH_PARAMS; IN_UNION] THEN ASM_MESON_TAC[]);;

let LH_FIELD_SLOT = prove
 (`!ds m l s r n t.
    lh_binders ds /\ lh_scope l (lh_close ds (lh_sort_tm lh_zero)) /\
    lh_uscope m (lh_close ds (lh_sort_tm lh_zero)) /\
    lh_reads s r (lh_close ds (lh_sort_tm lh_zero)) /\
    n < LENGTH ds /\ EL n ds = lh_assume t
    ==> lh_scope (n+l) t /\ lh_uscope m t /\ lh_reads s r t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT; LH_BINDERS; ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var (lhs (concl th)))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CLOSE; ITLIST; LH_BIND; LH_SCOPE; LH_USCOPE;
    LH_PARAMS; IN_UNION; LH_READS]) THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EL; HD; TL; LH_ENTRY_INJ; LT_SUC]) THENL
   [REWRITE_TAC[ADD_CLAUSES; LH_USCOPE] THEN ASM_MESON_TAC[];
    FIRST_ASSUM(MP_TAC o ISPECL [`m:num`;`SUC l`;`s:lh_symbol->bool`;`r:num->num`;
      `i:num`;`t':lh_term`]) THEN REWRITE_TAC[ADD_CLAUSES; LH_BINDERS; LH_USCOPE] THEN ASM_MESON_TAC[]]);;

let LH_ROOT_FIELD_ACCESS = prove
 (`!c e m r cap fs ps h f.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let T = lh_close (lh_fields c) (lh_sort_tm lh_zero) in
    lh_prepared sigs /\ lh_check_families e m r cap fs ps h /\ MEM f fs /\ MEM c (lh_ctors f)
    ==> lh_scope (LENGTH ps) T /\ lh_uscope m T /\ lh_reads (lh_vocab sigs) r T`,
  MATCH_MP_TAC LH_CTOR_INDUCT THEN REWRITE_TAC[LET_DEF; LET_END_DEF; LH_FIELDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_ctor_ok (APPEND e (lh_permit r (lh_headers m fs))) m r cap fs ps h f
                  (lh_con a0 a1 a2 a3)` MP_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]) THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_CTOR_OK; LET_DEF; LET_END_DEF; LH_HAS] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_ALIGN_ARITY) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ALL; LH_SCOPED; LH_CON_TAIL] o MATCH_MP LH_EQ_SUPPORT) THEN
  SUBGOAL_THEN `lh_known (APPEND e (lh_permit r (lh_headers m fs))) r
                  (lh_derives (APPEND e (lh_permit r (lh_headers m fs))) m r cap)`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p ->
    STRIP_ASSUME_TAC(REWRITE_RULE[LH_CON_TAIL] (MATCH_MP LH_KNOWN_EQ (CONJ th p))))) THEN
  ASM_REWRITE_TAC[LH_CLOSE_SCOPE; LH_SCOPE] THEN
  ASM_MESON_TAC[LH_FIELDS_CLOSED; LH_FIELDS_LEVELS; LH_CLOSE_SCOPE]);;

let LH_FEED_READS = prove
 (`!xs s r q. ALL (lh_reads s r) xs /\ (!i. lh_reads s r (q i))
    ==> !i. lh_reads s r (lh_feed q xs i)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FEED; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH]);;

let LH_OPEN_ACCESS = prove
 (`!t s m r ps us qs.
    lh_scope (LENGTH qs) t /\ ALL (lh_lscope m) us /\
    ALL (lh_scoped m ps) qs /\ ALL (lh_reads s r) qs /\
    lh_reads s r (lh_inst (lh_actuals us) t)
    ==> let a = lh_open_many qs (lh_inst (lh_actuals us) t) in
        lh_scope (LENGTH ps) a /\ lh_uscope m a /\ lh_reads s r a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_OPEN_MANY] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < LENGTH qs ==> lh_scoped m ps (lh_feed lh_var qs i)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_FEED_AT] THEN
    ASM_MESON_TAC[MEM_EL; LENGTH_REVERSE; LH_MEM_REVERSE; ALL_MEM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_SUB_SCOPE THEN EXISTS_TAC `LENGTH (qs:lh_term list)` THEN
    ASM_REWRITE_TAC[LH_INST; LH_MAP_LEVELS_SCOPE; LH_SUB_OK] THEN ASM_MESON_TAC[LH_SCOPED];
    MATCH_MP_TAC LH_SUB_USCOPE THEN CONJ_TAC THENL
     [SUBGOAL_THEN `!i. lh_lscope m (lh_actuals us i)` ASSUME_TAC THENL
       [GEN_TAC THEN REWRITE_TAC[LH_ACTUALS] THEN COND_CASES_TAC THENL
         [ASM_MESON_TAC[ALL_MEM; MEM_EL]; REWRITE_TAC[LH_LSCOPE; LH_LVARS; NOT_IN_EMPTY]];
        ASM_MESON_TAC[LH_USCOPE; LH_LSCOPE; LH_INST_PARAMS]];
      REWRITE_TAC[LH_INST; LH_MAP_LEVELS_USES] THEN ASM_MESON_TAC[LH_SCOPE_USES; LH_SCOPED]];
    MATCH_MP_TAC LH_READS_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LH_FEED_READS THEN ASM_REWRITE_TAC[LH_READS]]);;

let LH_INST_FIELD_READS = prove
 (`!c S r us n f.
    lh_reads S r (lh_inst (lh_actuals us) (lh_con_type n f c))
    ==> lh_reads S r (lh_inst (lh_actuals us) (lh_close (lh_fields c) (lh_sort_tm lh_zero)))`,
  MATCH_MP_TAC LH_CTOR_INDUCT THEN REWRITE_TAC[LH_CON_TYPE; LH_CON_TAIL; LH_FIELDS;
    LH_INST; LH_CLOSE_MAP; LH_MAP_LEVELS; LH_LSUB] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o MATCH_MP LH_FIELDS_CLOSED o
    CONJUNCT1 o MATCH_MP LH_FIELDS_CLOSED));;

let LH_SPECIAL_FIELD_ACCESS = prove
 (`!sigs m r cap ps us qs f c.
    let T = lh_close (lh_fields (lh_special_ctor ps us qs c)) (lh_sort_tm lh_zero) in
    lh_prepared sigs /\ lh_k52 sigs m r cap ps us qs f /\
    lh_decl sigs m r cap (lh_cname c) us (lh_inst (lh_actuals us) (lh_con_type (LENGTH us) f c)) /\
    lh_tscope (LENGTH (lh_pars f)) (lh_fields c)
    ==> lh_scope (LENGTH ps) T /\ lh_uscope m T /\ lh_reads (lh_vocab sigs) r T`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`lh_close (lh_fields c) (lh_sort_tm lh_zero)`;`lh_vocab sigs`;
    `m:num`;`r:num->num`;`ps:lh_entry list`;`us:lh_level list`;`qs:lh_term list`] LH_OPEN_ACCESS) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_K52]) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[LH_CLOSE_SCOPE; LH_SCOPE];
      ASM_MESON_TAC[LH_DECL; LH_ARGUMENTS];
      ASM_MESON_TAC[LH_PREFIX; LH_SPINE_ARGUMENT_SCOPE];
      SUBGOAL_THEN `lh_known sigs r (lh_derives sigs m r cap)` ASSUME_TAC THENL
       [ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS];
        ASM_MESON_TAC[LH_KNOWN_PREFIX; LH_CALL; LH_READS_APPS]];
      MATCH_MP_TAC LH_INST_FIELD_READS THEN MAP_EVERY EXISTS_TAC [`LENGTH (us:lh_level list)`;
        `f:lh_family`] THEN ASM_MESON_TAC[LH_READS_DECL; LH_PREPARED; LH_REGISTER]];
    REWRITE_TAC[LH_SPECIAL_CTOR; LET_DEF; LET_END_DEF; LH_FIELDS; LH_TOPEN; LH_OPEN_MANY;
      LH_INST; LH_CLOSE_MAP; LH_CLOSE_SUB; LH_MAP_LEVELS; LH_LSUB; LH_SUB; LH_TINST]]);;
