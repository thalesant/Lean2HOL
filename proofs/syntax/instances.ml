(* Numerical levels have a canonical source spelling. Grounding below
   computes a numerical copy. The caller retains the written term. *)
let LH_NUMLEVEL = new_recursive_definition num_RECURSION
 `lh_numlevel 0 = lh_zero /\
  (!n. lh_numlevel (SUC n) = lh_succ (lh_numlevel n))`;;

let LH_NUMLEVEL_EVAL = prove
 (`!n r. lh_leval r (lh_numlevel n) = n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[LH_NUMLEVEL; LH_LEVAL]);;

let LH_NUMLEVEL_VARS = prove
 (`!n. lh_lvars (lh_numlevel n) = {}`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[LH_NUMLEVEL; LH_LVARS]);;

let LH_GROUND = new_definition
 `lh_ground r = lh_map_levels (lh_numlevel o lh_leval r)`;;

let LH_GROUND_INST = prove
 (`!t s r. lh_ground r (lh_inst s t) = lh_ground (lh_leval r o s) t`,
  REWRITE_TAC[LH_INST; LH_GROUND; LH_MAP_LEVELS_COMPOSE] THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; LH_LEVAL_SUB]);;

let LH_GROUND_IDEMPOTENT = prove
 (`!t r q. lh_ground q (lh_ground r t) = lh_ground r t`,
  REWRITE_TAC[LH_GROUND; LH_MAP_LEVELS_COMPOSE] THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; LH_NUMLEVEL_EVAL]);;

let LH_GROUND_CLOSED = prove
 (`!t r. lh_params (lh_ground r t) = {}`,
  REWRITE_TAC[LH_GROUND] THEN MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_MAP_LEVELS; LH_PARAMS; o_THM; LH_NUMLEVEL_VARS; UNION_EMPTY] THEN
  REWRITE_TAC[EXTENSION; LH_IN_COLLECT; MEM_MAP; NOT_IN_EMPTY] THEN
  MESON_TAC[o_THM; LH_NUMLEVEL_VARS; NOT_IN_EMPTY]);;

let LH_GROUND_AGREE = prove
 (`!t r q. (!i. i IN lh_params t ==> r i = q i) ==> lh_ground r t = lh_ground q t`,
  REWRITE_TAC[LH_GROUND] THEN MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_MAP_LEVELS; LH_PARAMS; LH_TERM_INJ; IN_UNION; o_THM; MAP_o] THEN
  MESON_TAC[LH_LEVAL_AGREE; LH_LEVELS_AGREE]);;

let LH_INST_PARAMS = prove
 (`!t s i. i IN lh_params (lh_inst s t) <=>
            ?j. j IN lh_params t /\ i IN lh_lvars (s j)`,
  REWRITE_TAC[LH_INST] THEN MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_PARAMS; LH_MAP_LEVELS; IN_UNION; LH_LVARS_SUB; NOT_IN_EMPTY;
           LH_IN_COLLECT; MEM_MAP] THEN MESON_TAC[LH_LVARS_SUB]);;

let LH_USCOPE = new_definition
 `lh_uscope n t <=> !i. i IN lh_params t ==> i < n`;;

let LH_INST_SCOPE = prove
 (`!n m s t.
     lh_uscope n t /\ (!i. i < n ==> lh_lscope m (s i))
     ==> lh_uscope m (lh_inst s t)`,
  REWRITE_TAC[LH_USCOPE; LH_INST_PARAMS; LH_LSCOPE] THEN MESON_TAC[]);;

let LH_CONSTANT_INSTANCE = prove
 (`!n m r cap us t.
     lh_arguments n m r cap us /\ lh_uscope n t
     ==> lh_uscope m (lh_inst (lh_actuals us) t) /\
         lh_ground r (lh_inst (lh_actuals us) t) =
         lh_ground (\i. EL i (MAP (lh_leval r) us)) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_GROUND_INST] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LH_INST_SCOPE THEN EXISTS_TAC `n:num` THEN
    ASM_MESON_TAC[LH_ARGUMENT_AT];
    MATCH_MP_TAC LH_GROUND_AGREE THEN REWRITE_TAC[o_THM] THEN
    ASM_MESON_TAC[LH_USCOPE; LH_ARGUMENT_AT]]);;

let LH_GROUND_LIST_AGREE = prove
 (`!ts r q. (!i. i IN lh_collect lh_params ts ==> r i = q i)
            ==> MAP (lh_ground r) ts = MAP (lh_ground q) ts`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MAP_EQ THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[LH_GROUND_AGREE; LH_IN_COLLECT]);;

let LH_FINITE_TERMS = prove
 (`!ts r. ?q. lh_fs q /\ MAP (lh_ground q) ts = MAP (lh_ground r) ts`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`lh_collect lh_params ts`; `r:num->num`] LH_FINITE_AGREEMENT) THEN
  SIMP_TAC[LH_COLLECT_FINITE; LH_PARAMS_FINITE] THEN MESON_TAC[LH_GROUND_LIST_AGREE]);;
