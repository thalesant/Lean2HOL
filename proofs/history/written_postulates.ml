let LH_WR_POST_KEYS = prove
 (`!a catalog cap e c n t. lh_wr_step catalog cap e a /\
    FST a = lh_ordinary c n t lh_postulate
    ==> !ns. MEM (lh_checked c ns) (lh_wr_items a) <=>
              ?s. MEM s (SND (SND a)) /\ ns = list_of_seq s n`,
  REWRITE_TAC[LH_WR_STEP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST (SND (a:lh_tx#lh_item list#(num->num)list)) = [lh_sig c n t]`
    ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM ALL_MEM]) THEN
    ASM_REWRITE_TAC[LH_WR_TRANSACTION; LH_PUBLIC_BODY; APPEND_LCANCEL] THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `SND(SND(a:lh_tx#lh_item list#(num->num)list))` list_CASES) THEN
    ASM_MESON_TAC[MEM];
    ASM_REWRITE_TAC[LH_WR_ITEMS; MEM_APPEND; MEM; LH_MEM_FLAT;
                    LH_GRANTS; ITLIST; LH_GRANT; APPEND; LH_FORMAL_KEY;
                    distinctness "lh_item"; injectivity "lh_item"; I_THM]]);;

let LH_WR_TEST = new_definition
 `lh_wr_test (k:num->A->bool) w raw (a:lh_tx#lh_item list#(num->num)list) <=>
    !c n t s. FST a = lh_ordinary c n t lh_postulate /\ MEM s (SND (SND a)) ==>
      let ns = list_of_seq s n in
      raw (lh_global c ns) IN lh_el k (lh_eval k w (lh_from_list ns) (\i. lh_star k) t)`;;

let LH_WR_EXACT_TEST = prove
 (`!a catalog cap e k:num->A->bool w raw.
    lh_wr_step catalog cap e a ==>
    (lh_raw_test k w raw (lh_contribution (lh_wr_record a)) (FST (lh_wr_record a)) <=>
     lh_wr_test k w raw a)`,
  REWRITE_TAC[LH_WR_POST; LH_RAW_TEST; LH_WR_TEST; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`c:num`; `n:num`; `t:lh_term`; `list_of_seq (s:num->num) n`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
      REWRITE_TAC[MATCH_MP LH_WR_POST_KEYS (CONJ p q)] THEN
      EXISTS_TAC `s:num->num` THEN ASM_REWRITE_TAC[]));
    FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
      MP_TAC(SPEC `ns:num list` (MATCH_MP LH_WR_POST_KEYS (CONJ p q))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

let LH_WR_TABLE = new_definition
 `lh_wr_table (k:num->A->bool) raw l =
    lh_prefix_table k raw (lh_concrete_handler k) (MAP lh_wr_record l)`;;

let LH_WR_TESTS = new_definition
 `lh_wr_tests (k:num->A->bool) raw l <=>
    !xs a ys. l = APPEND xs (CONS a ys) ==>
      lh_wr_test k (lh_wr_table k raw xs) raw a`;;

let LH_WR_AX = prove
 (`!l k:num->A->bool raw handler e w catalog cap.
    lh_wr_history catalog cap e l ==>
    (lh_ax k raw handler e w (MAP lh_wr_record l) <=>
     !xs a ys. l = APPEND xs (CONS a ys) ==>
       lh_wr_test k (lh_build k raw handler e w (MAP lh_wr_record xs)) raw a)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_AX; MAP] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL];
    REPEAT GEN_TAC THEN REWRITE_TAC[LH_WR_HISTORY; MAP; LH_AX; GEN_ALL(CONJUNCT2 (SPEC_ALL LH_WR_OUTPUT))] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LH_WR_EXACT_TEST th]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`; `raw:lh_symbol->A`;
      `handler:lh_item list->(lh_symbol->A list->A)->
        (lh_tx#lh_item list#(lh_item list)list)->(lh_symbol->A list->A)`;
      `APPEND e (lh_wr_items h)`;
      `lh_advance (k:num->A->bool) raw handler e w (lh_wr_record h)`;
      `catalog:lh_item list->lh_role->num->lh_term->bool`; `cap:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN X_GEN_TAC `xs:(lh_tx#lh_item list#(num->num)list)list` THEN
      STRUCT_CASES_TAC(ISPEC `xs:(lh_tx#lh_item list#(num->num)list)list` list_CASES) THEN
      REWRITE_TAC[APPEND; CONS_11; LH_BUILD; MAP; LH_WR_OUTPUT] THEN ASM_MESON_TAC[];
      DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`[]:(lh_tx#lh_item list#(num->num)list)list`;
           `h:lh_tx#lh_item list#(num->num)list`;
           `t:(lh_tx#lh_item list#(num->num)list)list`]) THEN
        REWRITE_TAC[APPEND; MAP; LH_BUILD];
        REPEAT GEN_TAC THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL
          [`CONS h (xs:(lh_tx#lh_item list#(num->num)list)list)`;
           `a:lh_tx#lh_item list#(num->num)list`;
           `ys:(lh_tx#lh_item list#(num->num)list)list`]) THEN
        ASM_REWRITE_TAC[APPEND; MAP; LH_BUILD; LH_WR_OUTPUT]]]]);;
