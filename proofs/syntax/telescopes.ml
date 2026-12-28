(* Traverse outermost first, passing one more binder at each step. *)
let LH_TSCOPE = new_recursive_definition list_RECURSION
 `(!n. lh_tscope n [] <=> T) /\
  (!n e es. lh_tscope n (CONS e es) <=>
             lh_entry_scope n e /\ lh_tscope (SUC n) es)`;;

let LH_TSUB = new_recursive_definition list_RECURSION
 `(!s. lh_tsub s [] = []) /\
  (!s e es. lh_tsub s (CONS e es) =
            CONS (lh_emap (lh_sub s) e) (lh_tsub (lh_lift s) es))`;;

let LH_TREN = new_definition
 `lh_tren r = lh_tsub (lh_var o r)`;;

let LH_TMAP = new_definition
 `lh_tmap p = MAP (lh_emap (lh_map_levels p))`;;

let LH_CLOSE = new_definition
 `lh_close es b = ITLIST lh_bind es b`;;

let LH_TSCOPE_APPEND = prove
 (`!es fs n. lh_tscope n (APPEND es fs) <=>
             lh_tscope n es /\ lh_tscope (LENGTH es + n) fs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; LH_TSCOPE; LENGTH; ADD_CLAUSES] THEN
  MESON_TAC[]);;

let LH_TSCOPE_SNOC = prove
 (`!es e n. lh_tscope n (APPEND es [e]) <=>
            lh_tscope n es /\ lh_entry_scope (LENGTH es + n) e`,
  REWRITE_TAC[LH_TSCOPE_APPEND; LH_TSCOPE]);;

let LH_ENTRY_AT = prove
 (`!es n i. lh_tscope n es /\ i < LENGTH es ==> lh_entry_scope (i+n) (EL i es)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_TSCOPE; LENGTH; CONJUNCT1 LT] THEN
  X_GEN_TAC `n:num` THEN X_GEN_TAC `j:num` THEN MP_TAC(SPEC `j:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `i:num` SUBST1_TAC)) THEN
  REWRITE_TAC[EL; HD; TL; ADD_CLAUSES; LT_SUC; LT_0] THENL
   [SIMP_TAC[];
    FIRST_ASSUM(MP_TAC o SPECL [`SUC n`; `i:num`]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN MESON_TAC[]]);;

let LH_LOCAL_SCOPE = prove
 (`!es n i e. lh_tscope n es /\ lh_local es i e ==> lh_entry_scope (LENGTH es+n) e`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_LOCAL; LENGTH; CONJUNCT1 LT; LH_TSCOPE; REVERSE] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[EL_APPEND; LENGTH_REVERSE] THEN
  ASM_CASES_TAC `i < LENGTH (t:lh_entry list)` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`SUC n`; `i:num`; `e:lh_entry`]) THEN
    ASM_REWRITE_TAC[LH_LOCAL; ADD_CLAUSES] THEN MESON_TAC[];
    SUBGOAL_THEN `i = LENGTH (t:lh_entry list) \/ ~(i < SUC (LENGTH t))` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[LT_REFL; SUB_REFL; EL; HD] THEN
    MESON_TAC[LH_ENTRY_WEAKEN]]);;

let LH_TSUB_LENGTH = prove
 (`!es s. LENGTH (lh_tsub s es) = LENGTH es`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_TSUB; LENGTH]);;

let LH_TSUB_ID = prove
 (`!es. lh_tsub lh_var es = es`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_TSUB; LH_LIFT_ID; LH_ENTRY_SUB_ID]);;

let LH_TSUB_COMPOSE = prove
 (`!es s q. lh_tsub q (lh_tsub s es) = lh_tsub (lh_sub q o s) es`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_TSUB; LH_ENTRY_SUB_COMPOSE; LH_LIFT_COMPOSE]);;

let LH_TSUB_APPEND = prove
 (`!es fs s. lh_tsub s (APPEND es fs) =
             APPEND (lh_tsub s es) (lh_tsub (ITER (LENGTH es) lh_lift s) fs)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; LH_TSUB; LENGTH; ITER_ALT]);;

let LH_TSUB_SCOPE = prove
 (`!es n m s. lh_tscope n es /\ lh_sub_ok n m s ==> lh_tscope m (lh_tsub s es)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_TSCOPE; LH_TSUB] THEN
  ASM_MESON_TAC[LH_ENTRY_SUB_SCOPE; LH_LIFT_OK]);;

let LH_TREN_SCOPE = prove
 (`!es n m r. lh_tscope n es /\ lh_ren_ok n m r ==> lh_tscope m (lh_tren r es)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_TREN] THEN
  MATCH_MP_TAC LH_TSUB_SCOPE THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[LH_SUB_OK; o_THM; LH_SCOPE; GSYM LH_REN_OK]);;

let LH_TREN_COMPOSE = prove
 (`!es r q. lh_tren q (lh_tren r es) = lh_tren (q o r) es`,
  REWRITE_TAC[LH_TREN; LH_TSUB_COMPOSE] THEN REPEAT GEN_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; LH_SUB; o_THM]);;

let LH_TWEAKEN = prove
 (`!es n d. lh_tscope n es ==> lh_tscope (d+n) (lh_tren (\i. d+i) es)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_TREN_SCOPE THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[LH_REN_OK; LT_ADD_LCANCEL]);;

let LH_TMAP_SCOPE = prove
 (`!es n p. lh_tscope n (lh_tmap p es) <=> lh_tscope n es`,
  REWRITE_TAC[LH_TMAP] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; LH_TSCOPE; LH_ENTRY_MAP_SCOPE]);;

let LH_TMAP_SUB = prove
 (`!es s p. lh_tmap p (lh_tsub s es) =
            lh_tsub (lh_map_levels p o s) (lh_tmap p es)`,
  REWRITE_TAC[LH_TMAP] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; LH_TSUB; LH_ENTRY_MAP_SUB; LH_LIFT_MAP]);;

let LH_CLOSE_SCOPE = prove
 (`!es b n. lh_scope n (lh_close es b) <=>
            lh_tscope n es /\ lh_scope (LENGTH es + n) b`,
  REWRITE_TAC[LH_CLOSE] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; LH_BIND_SCOPE; LH_TSCOPE; LENGTH; ADD_CLAUSES] THEN MESON_TAC[]);;

let LH_CLOSE_SUB = prove
 (`!es b s. lh_sub s (lh_close es b) =
            lh_close (lh_tsub s es) (lh_sub (ITER (LENGTH es) lh_lift s) b)`,
  REWRITE_TAC[LH_CLOSE] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; LH_BIND_SUB; LH_TSUB; LENGTH; ITER_ALT]);;

let LH_CLOSE_MAP = prove
 (`!es b p. lh_map_levels p (lh_close es b) =
            lh_close (lh_tmap p es) (lh_map_levels p b)`,
  REWRITE_TAC[LH_CLOSE; LH_TMAP] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; MAP; LH_BIND_MAP]);;

let LH_TSUB_AT = prove
 (`!es i s. i < LENGTH es ==>
     EL i (lh_tsub s es) = lh_emap (lh_sub (ITER i lh_lift s)) (EL i es)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[LH_TSUB; EL; HD; TL; ITER_ALT; LT_SUC]);;

let LH_ITER_LIFT_BOUND = prove
 (`!d i s. i < d ==> ITER d lh_lift s i = lh_var i`,
  INDUCT_TAC THEN REWRITE_TAC[CONJUNCT1 LT] THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ITER; LH_LIFT_CLAUSES; LT_SUC; LH_RENAME]);;

let LH_ITER_LIFT_FREE = prove
 (`!d i s. ITER d lh_lift s (d+i) = lh_weaken d (s i)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; ADD_CLAUSES; LH_LIFT_CLAUSES; LH_WEAKEN_ZERO] THEN
  REWRITE_TAC[GSYM LH_WEAKEN_ONE; LH_WEAKEN_ADD; ONE; ADD_CLAUSES]);;

let LH_LIFT_WEAKEN = prove
 (`!d s t. lh_sub (ITER d lh_lift s) (lh_weaken d t) = lh_weaken d (lh_sub s t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_WEAKEN; LH_SUB_RENAME; LH_RENAME_SUB] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; LH_ITER_LIFT_FREE; LH_WEAKEN]);;

let LH_ENTRY_MAP_ID = prove
 (`!e. lh_emap (lh_map_levels I) e = e`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_EMAP; LH_MAP_LEVELS_ID]);;

let LH_ENTRY_MAP_COMPOSE = prove
 (`!e p q. lh_emap (lh_map_levels q) (lh_emap (lh_map_levels p) e) =
           lh_emap (lh_map_levels (q o p)) e`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_EMAP; LH_MAP_LEVELS_COMPOSE]);;

let LH_TMAP_ID = prove
 (`!es. lh_tmap I es = es`,
  REWRITE_TAC[LH_TMAP] THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; LH_ENTRY_MAP_ID]);;

let LH_TMAP_COMPOSE = prove
 (`!es p q. lh_tmap q (lh_tmap p es) = lh_tmap (q o p) es`,
  REWRITE_TAC[LH_TMAP] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; LH_ENTRY_MAP_COMPOSE]);;

let LH_TINST = new_definition
 `lh_tinst s = lh_tmap (lh_lsub s)`;;

let LH_TGROUND = new_definition
 `lh_tground r = lh_tmap (lh_numlevel o lh_leval r)`;;

let LH_TINST_COMPOSE = prove
 (`!es s q. lh_tinst q (lh_tinst s es) = lh_tinst (lh_lsub q o s) es`,
  REWRITE_TAC[LH_TINST; LH_TMAP_COMPOSE] THEN REPEAT GEN_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; LH_LSUB_COMPOSE]);;

let LH_TGROUND_INST = prove
 (`!es s r. lh_tground r (lh_tinst s es) = lh_tground (lh_leval r o s) es`,
  REWRITE_TAC[LH_TGROUND; LH_TINST; LH_TMAP_COMPOSE] THEN REPEAT GEN_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; LH_LEVAL_SUB]);;

let LH_TINST_SUB = prove
 (`!es s p. lh_tinst p (lh_tsub s es) = lh_tsub (lh_inst p o s) (lh_tinst p es)`,
  REWRITE_TAC[LH_TINST; LH_INST; LH_TMAP_SUB]);;

let LH_TGROUND_SUB = prove
 (`!es s r. lh_tground r (lh_tsub s es) = lh_tsub (lh_ground r o s) (lh_tground r es)`,
  REWRITE_TAC[LH_TGROUND; LH_GROUND; LH_TMAP_SUB]);;

let LH_ENTRY_GROUND_AGREE = prove
 (`!e r q. (!i. i IN lh_entry_params e ==> r i = q i)
           ==> lh_emap (lh_ground r) e = lh_emap (lh_ground q) e`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN
  REWRITE_TAC[LH_ENTRY_PARAMS; LH_EMAP; LH_ENTRY_INJ; IN_UNION] THEN
  MESON_TAC[LH_GROUND_AGREE]);;

let LH_TGROUND_AGREE = prove
 (`!es r q. (!i. i IN lh_collect lh_entry_params es ==> r i = q i)
            ==> lh_tground r es = lh_tground q es`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LH_TGROUND; LH_TMAP; GSYM LH_GROUND] THEN MATCH_MP_TAC MAP_EQ THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[LH_ENTRY_GROUND_AGREE; LH_IN_COLLECT]);;

(* Free universe parameters of an iterated binder are those of its
   entries together with those of the body. *)
let LH_BIND_PARAMS = prove
 (`!e b. lh_params (lh_bind e b) = lh_entry_params e UNION lh_params b`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN
  REWRITE_TAC[LH_BIND; LH_ENTRY_PARAMS; LH_PARAMS; UNION_ASSOC]);;

let LH_CLOSE_PARAMS = prove
 (`!es b. lh_params (lh_close es b) = lh_collect lh_entry_params es UNION lh_params b`,
  REWRITE_TAC[LH_CLOSE] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; LH_BIND_PARAMS; LH_COLLECT_CLAUSES; UNION_EMPTY; UNION_ASSOC]);;

let LH_TINST_PARAMS = prove
 (`!es s i. i IN lh_collect lh_entry_params (lh_tinst s es) <=>
             ?j. j IN lh_collect lh_entry_params es /\ i IN lh_lvars (s j)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`lh_close es (lh_var 0)`; `s:num->lh_level`; `i:num`] LH_INST_PARAMS) THEN
  REWRITE_TAC[LH_TINST; LH_INST; LH_CLOSE_MAP; LH_MAP_LEVELS; LH_CLOSE_PARAMS;
              LH_PARAMS; UNION_EMPTY]);;

let LH_TINST_SCOPE = prove
 (`!n m s es.
     (!i. i IN lh_collect lh_entry_params es ==> i < n) /\
     (!i. i < n ==> lh_lscope m (s i))
     ==> !j. j IN lh_collect lh_entry_params (lh_tinst s es) ==> j < m`,
  REWRITE_TAC[LH_TINST_PARAMS; LH_LSCOPE] THEN MESON_TAC[]);;

let LH_TGROUND_CLOSED = prove
 (`!es r. lh_collect lh_entry_params (lh_tground r es) = {}`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`lh_close es (lh_var 0)`; `r:num->num`] LH_GROUND_CLOSED) THEN
  REWRITE_TAC[LH_TGROUND; LH_GROUND; LH_CLOSE_MAP; LH_MAP_LEVELS; LH_CLOSE_PARAMS;
              LH_PARAMS; UNION_EMPTY]);;
