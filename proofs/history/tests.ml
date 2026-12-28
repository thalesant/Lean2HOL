(* Same spelling of level parameter 0 in two different scopes.
   Check A.{u} : Sort u at u = 0. A caller with u = 1 asks for A.{0}. *)
let LH_LEVEL_RECORD = new_definition
 `lh_level_record =
    (lh_ordinary 4 1 (lh_sort_tm (lh_param 0)) lh_postulate,
     [lh_sig 4 1 (lh_sort_tm (lh_param 0))],[[lh_checked 4 [0]]])`;;

let LH_LEVEL_ADMIT = prove
 (`!catalog. lh_program catalog 1 [] [lh_level_record] /\
     lh_record_run [] [lh_level_record] =
        [lh_sig 4 1 (lh_sort_tm (lh_param 0)); lh_checked 4 [0]]`,
  REWRITE_TAC[LH_LEVEL_RECORD; LH_RECORD_RUN; LH_RECORD_OUT; LH_STEP_CHECK; LH_PROGRAM;
    LH_CONCAT_MAP; FST; SND; ITLIST; I_THM; APPEND; NOT_CONS_NIL; ALL; LH_PAYLOAD] THEN
  GEN_TAC THEN EXISTS_TAC `\i:num. 0` THEN
  REWRITE_TAC[LH_TRANSACTION; LH_ORDINARY_OK; LH_FRESH_ONE; MEM; LH_BODY_OK; LH_PUBLIC_BODY;
    LH_GRANTS; ITLIST; APPEND; LH_GRANT; LH_FORMAL_KEY; LH_FORM; LH_TYPE_EQ;
    num_CONV `1`; list_of_seq] THEN
  EXISTS_TAC `lh_succ (lh_param 0)` THEN
  CONJ_TAC THENL [REWRITE_TAC[LH_LEVAL; LE_REFL]; MATCH_MP_TAC LH_SORT_INTRO THEN
    REWRITE_TAC[LH_LSCOPE; LH_LVARS; IN_SING; LH_LEVAL] THEN ARITH_TAC]);;

let LH_FOREIGN_CALL = prove
 (`!r. r 0 = 1 ==>
    let e = lh_record_run [] [lh_level_record] in
      lh_decl e 1 r 1 4 [lh_zero] (lh_sort_tm lh_zero) /\
      (!a. ~lh_decl e 1 r 1 4 [lh_param 0] a) /\
      lh_derives e 1 r 1 (lh_eq [] (lh_const_tm 4 [lh_zero])
                           (lh_const_tm 4 [lh_zero]) (lh_sort_tm lh_zero))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; CONJUNCT2 (SPEC `lh_catalog` LH_LEVEL_ADMIT)] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `e = [lh_sig 4 1 (lh_sort_tm (lh_param 0));lh_checked 4 [0]]` THEN
  SUBGOAL_THEN `lh_decl e 1 r 1 4 [lh_zero] (lh_sort_tm lh_zero)` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[LH_DECL; LH_INSTANCE_OK; MEM; MAP; LH_LEVAL] THEN
    MAP_EVERY EXISTS_TAC [`1`;`lh_sort_tm (lh_param 0)`] THEN
    REWRITE_TAC[LH_ARGUMENTS; ALL; LENGTH; LH_LSCOPE; LH_LVARS; NOT_IN_EMPTY; LH_INST;
      LH_MAP_LEVELS; LH_ACTUALS; LH_LSUB; EL; HD; LH_LEVAL; ARITH]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC LH_MISSING_INSTANCE THEN EXPAND_TAC "e" THEN
    ASM_REWRITE_TAC[MEM; distinctness "lh_item"; injectivity "lh_item"; MAP; LH_LEVAL;
      CONS_11; ARITH];
    MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx []]` THEN
    REWRITE_TAC[ALL; MEM; LH_EMPTY_CTX; LH_SCOPED; LH_SCOPE; LH_USCOPE; LH_PARAMS;
      LH_COLLECT_CLAUSES; LH_LVARS; UNION_EMPTY; NOT_IN_EMPTY; LH_EQUATION] THEN
    DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN REPLICATE_TAC 2 DISJ2_TAC THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`4`;`[lh_zero]`;`[lh_zero]`] THEN
    ASM_REWRITE_TAC[ALL2; LH_LEQUIV] THEN ASM_MESON_TAC[]]);;

let LH_LEVEL_FOLD = prove
 (`!k:num->A->bool raw handler r d.
   lh_eval k (lh_build k raw handler [] (lh_initial k) [lh_level_record]) r d
             (lh_const_tm 4 [lh_zero]) = raw (lh_global 4 [0]) /\
   (r 0 = 1 ==> lh_build k raw handler [] (lh_initial k) [lh_level_record]
              (lh_global 4 [r 0]) [] = lh_bot k)`,
  REWRITE_TAC[LH_LEVEL_RECORD; LH_BUILD; LH_ADVANCE; LH_DECIDE; LH_CONTRIBUTION; FST; SND;
      LH_CONCAT_MAP; ITLIST; APPEND; I_THM; LH_EVAL; MAP; LH_LEVAL; LH_UPDATE; MEM;
      LH_AT_BODY; distinctness "lh_item"; injectivity "lh_item"; CONS_11; LH_INITIAL] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ARITH]);;

let LH_DEPENDENT_TEST = prove
 (`!k:num->A->bool raw handler. oc_sizes k ==>
    lh_program lh_catalog 2 [] (lh_two_posts (lh_succ lh_zero)) /\
    (lh_ax k raw handler [] (lh_initial k) (lh_two_posts (lh_succ lh_zero)) <=>
      raw (lh_global 0 []) IN lh_class k 1 /\
      raw (lh_global 1 []) IN lh_el k (raw (lh_global 0 [])))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`lh_catalog`;`2`;`lh_succ lh_zero`] LH_TEST_ADMIT) THEN
  ASM_SIMP_TAC[LH_TEST_PAIR; LH_LSCOPE; LH_LVARS; LH_LEVAL; LH_LSUB; NOT_IN_EMPTY; ARITH]);;

let LH_FALSE_TEST = prove
 (`!k:num->A->bool raw handler. oc_sizes k /\ raw (lh_global 0 []) = lh_bot k
    ==> lh_program lh_catalog 1 [] (lh_two_posts lh_zero) /\
        lh_ax k raw handler [] (lh_initial k) [lh_post 0 (lh_sort_tm lh_zero)] /\
        ~lh_ax k raw handler [] (lh_initial k) (lh_two_posts lh_zero)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lh_catalog`;`1`;`lh_zero`] LH_TEST_ADMIT) THEN
  ASM_SIMP_TAC[LH_TEST_FALSE; LH_LSCOPE; LH_LVARS; LH_LEVAL; LH_LSUB; NOT_IN_EMPTY;
    ARITH; LH_AX; LH_POST_AX; LH_EVAL; LH_EL_POINTS; LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT]);;
