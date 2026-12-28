let LH_PAIR_ACTUALS = prove
 (`!us ls. lh_lsub (lh_actuals us) o lh_actuals ls =
    lh_actuals (MAP (lh_lsub (lh_actuals us)) ls)`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; LH_ACTUALS; LENGTH_MAP] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[EL_MAP; LH_LSUB]);;

let LH_PAIR_ORIGINAL = prove
 (`!us qs.
    MAP (lh_lsub (lh_actuals us)) (lh_formals (LENGTH us)) = us /\
    MAP (lh_open_many qs o lh_inst (lh_actuals us)) (lh_vars (LENGTH qs) 0) = qs`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [LIST_EQ] THEN REWRITE_TAC[LH_FORMALS; LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
    SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ; LH_LSUB; LH_ACTUALS];
    MATCH_MP_TAC (MESON[REVERSE_REVERSE] `!a b:lh_term list. REVERSE a = REVERSE b ==> a = b`) THEN
    REWRITE_TAC[LH_VARS; MAP_REVERSE; REVERSE_REVERSE] THEN
    GEN_REWRITE_TAC I [LIST_EQ] THEN
    REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ; LENGTH_REVERSE] THEN
    SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ; o_THM; LH_INST; LH_MAP_LEVELS;
      ADD_CLAUSES; LH_OPEN_MANY; LH_SUB; LH_FEED_AT]]);;

let LH_PAIR_LIFT = prove
 (`!n s q. (!i. i < n ==> s i = q i)
     ==> !i. i < SUC n ==> lh_lift s i = lh_lift q i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[LH_LIFT_CLAUSES; LT_SUC]);;

let LH_PAIR_TSUB = prove
 (`!es n s q. lh_tscope n es /\ (!i. i < n ==> s i = q i)
     ==> lh_tsub s es = lh_tsub q es`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_TSUB; LH_TSCOPE; CONS_11] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `h:lh_entry` (cases "lh_entry")) THEN
    DISCH_THEN(DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_ENTRY_SCOPE]) THEN REWRITE_TAC[LH_EMAP] THEN
    ASM_MESON_TAC[LH_SUB_AGREE; LH_SCOPE_USES];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `SUC n` THEN ASM_MESON_TAC[LH_PAIR_LIFT]]);;

let LH_PAIR_UNDER = prove
 (`!d n t s q. lh_scope (d+n) t /\ (!i. i < n ==> s i = q i) ==>
    lh_sub (ITER d lh_lift s) t = lh_sub (ITER d lh_lift q) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_SUB_AGREE THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `i:num < d` THENL
   [ASM_SIMP_TAC[LH_ITER_LIFT_BOUND];
    SUBGOAL_THEN `i = d + (i - d) /\ i - d < n` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `i < d + n:num` ASSUME_TAC THENL
       [ASM_MESON_TAC[LH_SCOPE_USES]; ASM_ARITH_TAC];
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ASSUME `i = d + (i - d)`] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ASSUME `i = d + (i - d)`] THEN
      REWRITE_TAC[LH_ITER_LIFT_FREE] THEN ASM_MESON_TAC[]]]);;

let LH_PAIR_FEEDS = prove
 (`!q v xs i. i < LENGTH xs ==>
    (lh_sub v o (lh_inst q o lh_feed lh_var xs)) i =
    lh_feed lh_var (MAP (lh_sub v o lh_inst q) xs) i`,
  SIMP_TAC[LH_FEED_AT; o_THM; LENGTH_MAP; MAP_REVERSE; EL_MAP; LENGTH_REVERSE]);;

let LH_PAIR_ITER = prove
 (`!d s q v.
    lh_sub (ITER d lh_lift v) o (lh_inst q o ITER d lh_lift s) =
    ITER d lh_lift (lh_sub v o (lh_inst q o s))`,
  INDUCT_TAC THEN REWRITE_TAC[ITER] THEN REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th; LH_LIFT_COMPOSE; LH_INST; LH_LIFT_MAP]));;

(* Two successive specializations have the same written body as the
   single public specialization. Only the original owner must be scoped. *)
let LH_PAIR_CTOR = prove
 (`!ps us qs pars ls args c.
    lh_tscope (LENGTH args) (lh_fields c) /\
    ALL (lh_scope (LENGTH (lh_fields c) + LENGTH args)) (lh_results c)
    ==> lh_special_ctor ps us qs (lh_special_ctor pars ls args c) =
        lh_special_ctor ps (MAP (lh_lsub (lh_actuals us)) ls)
           (MAP (lh_open_many qs o lh_inst (lh_actuals us)) args) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_SPECIAL_CTOR; LET_DEF; LET_END_DEF; LH_CNAME; LH_FIELDS; LH_RESULTS;
    LH_TOPEN; LH_OPEN_MANY; LH_TSUB_LENGTH; LH_TINST; LH_TMAP; LENGTH_MAP] THEN
  REWRITE_TAC[GSYM LH_TMAP; GSYM LH_TINST; LH_SPECIAL_COMPOSE; LH_PAIR_ACTUALS] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC LH_PAIR_TSUB THEN EXISTS_TAC `LENGTH (args:lh_term list)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[LH_TINST; LH_TMAP_SCOPE]; SIMP_TAC[LH_PAIR_FEEDS]];
    REWRITE_TAC[GSYM MAP_o] THEN MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[o_THM; LH_SPECIAL_COMPOSE; LH_PAIR_ITER;
      LH_PAIR_ACTUALS] THEN MATCH_MP_TAC LH_PAIR_UNDER THEN EXISTS_TAC `LENGTH (args:lh_term list)` THEN
    CONJ_TAC THENL [REWRITE_TAC[LH_INST; LH_MAP_LEVELS_SCOPE] THEN
      ASM_MESON_TAC[ALL_MEM]; SIMP_TAC[LH_PAIR_FEEDS]]]);;
