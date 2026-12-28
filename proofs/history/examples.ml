let LH_POST = new_definition
 `lh_post c a =
    (lh_ordinary c 0 a lh_postulate,[lh_sig c 0 a],[[lh_checked c []]])`;;

let LH_TWO_POSTS = new_definition
 `lh_two_posts u = [lh_post 0 (lh_sort_tm u); lh_post 1 (lh_const_tm 0 [])]`;;

let LH_POST_RULE = prove
 (`!catalog cap e c a r. lh_ordinary_ok e r cap c 0 a lh_postulate
    ==> lh_step_check catalog cap e (lh_post c a)`,
  REWRITE_TAC[LH_POST; LH_STEP_CHECK; FST; SND; NOT_CONS_NIL; ALL; LH_PAYLOAD;
    LH_TRANSACTION; LH_GRANTS; LH_GRANT; ITLIST; LH_FORMAL_KEY; list_of_seq;
    LH_PUBLIC_BODY; APPEND] THEN MESON_TAC[]);;

let LH_USE_SORT = prove
 (`!e m r cap c u. MEM (lh_sig c 0 (lh_sort_tm u)) e /\ MEM (lh_checked c []) e /\
    lh_lscope 0 u /\ lh_lsub (lh_actuals []) u = u
    ==> lh_derives e m r cap (lh_eq [] (lh_const_tm c []) (lh_const_tm c []) (lh_sort_tm u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_EQ_INTRO THEN
  EXISTS_TAC `[lh_ctx []]` THEN
  ASM_REWRITE_TAC[LH_EMPTY_CTX; MEM; ALL; LH_SCOPED; LH_SCOPE; LH_USCOPE;
                  LH_PARAMS; LH_COLLECT_CLAUSES; NOT_IN_EMPTY; LH_EQUATION] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_LSCOPE; CONJUNCT1 LT]; ALL_TAC] THEN
  DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN REPLICATE_TAC 2 DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`c:num`;`[]:lh_level list`;`[]:lh_level list`] THEN
  ASM_REWRITE_TAC[LH_DECL; LH_INSTANCE_OK; MAP; ALL2] THEN
  SUBGOAL_THEN `MEM (lh_sig c 0 (lh_sort_tm u)) e /\ lh_arguments 0 m r cap [] /\
    lh_sort_tm u = lh_inst (lh_actuals []) (lh_sort_tm u)` MP_TAC THENL
   [ASM_REWRITE_TAC[LH_ARGUMENTS; ALL; LENGTH; LH_INST; LH_MAP_LEVELS];
    MESON_TAC[]]);;

let LH_TEST_ADMIT = prove
 (`!catalog cap u. lh_lscope 0 u /\ lh_lsub (lh_actuals []) u = u /\
    lh_leval (\i. 0) u < cap
    ==> lh_program catalog cap [] (lh_two_posts u) /\ ALL lh_plain_record (lh_two_posts u)`,
  REWRITE_TAC[LH_TWO_POSTS; LH_PROGRAM; ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_POST_RULE THEN EXISTS_TAC `\i:num. 0` THEN
    REWRITE_TAC[LH_ORDINARY_OK; LH_FRESH_ONE; MEM; LH_BODY_OK; LH_FORM; LH_TYPE_EQ] THEN
    EXISTS_TAC `lh_succ u` THEN ASM_SIMP_TAC[LH_SORT_INTRO; LH_LEVAL] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC LH_POST_RULE THEN EXISTS_TAC `\i:num. 0` THEN
    REWRITE_TAC[LH_ORDINARY_OK; LH_FRESH_ONE; LH_BODY_OK; LH_RECORD_OUT; LH_POST;
      FST; SND; LH_CONCAT_MAP; ITLIST; APPEND; I_THM; MEM; injectivity "lh_item";
      distinctness "lh_item"; ARITH; LH_FORM; LH_TYPE_EQ] THEN
    EXISTS_TAC `u:lh_level` THEN CONJ_TAC THENL [ASM_ARITH_TAC; MATCH_MP_TAC LH_USE_SORT THEN
      ASM_REWRITE_TAC[MEM]];
    REWRITE_TAC[LH_PLAIN; LH_POST; FST] THEN MESON_TAC[];
    REWRITE_TAC[LH_PLAIN; LH_POST; FST] THEN MESON_TAC[]]);;

let LH_POST_AX = prove
 (`!k:num->A->bool raw w c a.
     lh_raw_test k w raw (lh_contribution (lh_post c a)) (FST (lh_post c a)) <=>
     raw (lh_global c []) IN lh_el k (lh_eval k w (lh_from_list []) (\i. lh_star k) a)`,
  REWRITE_TAC[LH_POST; LH_RAW_TEST; LH_CONTRIBUTION; FST; SND; LH_CONCAT_MAP; ITLIST;
    I_THM; APPEND; MEM; injectivity "lh_tx"; distinctness "lh_item"; injectivity "lh_item"] THEN
  MESON_TAC[]);;

let LH_POST_INSTALL = prove
 (`!k:num->A->bool raw handler e w c a.
    lh_advance k raw handler e w (lh_post c a) (lh_global c []) [] = raw (lh_global c [])`,
  REWRITE_TAC[LH_ADVANCE; LH_POST; LH_DECIDE; LH_CONTRIBUTION; FST; SND; LH_CONCAT_MAP;
    ITLIST; I_THM; APPEND; LH_UPDATE; MEM; LH_AT_BODY]);;

let LH_TEST_PAIR = prove
 (`!k:num->A->bool raw handler u. oc_sizes k ==>
     (lh_ax k raw handler [] (lh_initial k) (lh_two_posts u) <=>
      raw (lh_global 0 []) IN lh_class k (lh_leval (lh_from_list []) u) /\
      raw (lh_global 1 []) IN lh_el k (raw (lh_global 0 [])))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LH_TWO_POSTS; LH_AX; LH_POST_AX; LH_EVAL; MAP; LH_POST_INSTALL] THEN
  ASM_SIMP_TAC[LH_EL_POINTS]);;

let LH_TEST_FALSE = prove
 (`!k:num->A->bool raw handler. oc_sizes k /\ raw (lh_global 0 []) = lh_bot k
    ==> ~(lh_ax k raw handler [] (lh_initial k) (lh_two_posts lh_zero))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`lh_zero`] LH_TEST_PAIR) THEN
  ASM_SIMP_TAC[LH_EL_POINTS; NOT_IN_EMPTY]);;
