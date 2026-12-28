let LH_OPENED_SUPPORT = prove
 (`!k:num->A->bool w r u us xs ts y rho d S n h.
    let ev = lh_eval k w r u in
    ALL (lh_scope h) ts /\ ALL (lh_uscope n) ts /\
    ALL (lh_reads S (lh_from_list (list_of_seq rho n))) ts /\
    lh_agrees S y w /\ LENGTH xs = h /\ LENGTH us = n /\
    list_of_seq rho n = MAP (lh_leval r) us
    ==> MAP ev (MAP (lh_open_many xs o lh_inst (lh_actuals us)) ts) =
        MAP (lh_eval k y rho (lh_row_values d (MAP ev xs))) ts`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OPENED_VECTOR;
    GSYM ALL_MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MAP_EQ THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `t:lh_term` THEN DISCH_TAC THEN
  ABBREV_TAC `v = lh_row_values d (MAP (lh_eval (k:num->A->bool) w r u) xs)` THEN
  TRANS_TAC EQ_TRANS `lh_eval (k:num->A->bool) w rho v t` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_SCOPE_EVAL_AT THEN MAP_EVERY EXISTS_TAC [`n:num`;`h:num`] THEN
    EXPAND_TAC "v" THEN ASM_SIMP_TAC[LH_ROW_VALUES; LENGTH_MAP] THEN
    ASM_MESON_TAC[LH_ARGUMENT_KEY];
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`rho:num->num`;`v:num->A`;
      `n:num`;`t:lh_term`] LH_KEY_EVAL) THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`rho:num->num`;`v:num->A`;
      `n:num`;`t:lh_term`] LH_KEY_EVAL) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[LH_EVAL_AGREE]]);;

let LH_SUPPLIED_RECURSION = prove
 (`!k:num->A->bool w r u us ps ls xs y rho d S n vs peers j.
    let ev = lh_eval k w r u and ss = lh_row_shapes vs j in
    let t = lh_row_body (lh_formals n) vs peers j in
    let E = lh_eval k y rho
      (lh_row_values (lh_row_values d (MAP ev ps)) (APPEND (MAP ev ls) (MAP ev xs))) in
    lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs j))) t /\
    lh_uscope n t /\ lh_reads S (lh_from_list (list_of_seq rho n)) t /\
    lh_agrees S y w /\ LENGTH ps = lh_pcount vs /\ LENGTH ls = lh_width vs /\
    LENGTH xs = LENGTH (lh_fields (lh_row_ctor vs j)) /\ LENGTH us = n /\
    list_of_seq rho n = MAP (lh_leval r) us
    ==> MAP ev (lh_row_args vs peers n j ps ls xs us) =
        MAP (\i. E (lh_recur_call (lh_formals n) vs peers (LENGTH ss) i (EL i ss)))
            (lh_children ss)`,
  REWRITE_TAC[LH_ROW_BODY; LET_DEF; LET_END_DEF; LH_APPS_SCOPE; LH_SPINE_USCOPE;
    LH_READS_APPS; ALL_APPEND; LH_ROW_ARGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `ss = lh_row_shapes vs j` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`u:num->A`;
    `us:lh_level list`;`APPEND ps (APPEND ls xs):lh_term list`;
    `MAP (\i. lh_recur_call (lh_formals n) vs peers (LENGTH ss) i (EL i ss)) (lh_children ss)`;
    `y:lh_symbol->A list->A`;`rho:num->num`;`d:num->A`;`S:lh_symbol->bool`;`n:num`;
    `(lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs j))`] LH_OPENED_SUPPORT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; ADD_ASSOC];
    REWRITE_TAC[MAP_APPEND; LH_STACK_APPEND; GSYM MAP_o; o_DEF]]);;

let LH_SUPPLIED_METHOD = prove
 (`!ev:lh_term->A vs ls j.
    j < LENGTH (lh_rows vs) /\ LENGTH ls = lh_width vs ==>
    EL (LENGTH vs + j) (MAP ev ls) = ev (EL (LENGTH (lh_rows vs) - SUC j) (REVERSE ls))`,
  REWRITE_TAC[LH_WIDTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH vs + j < LENGTH (ls:lh_term list) /\
    LENGTH (lh_rows vs) - SUC j < LENGTH ls /\
    LENGTH ls - SUC (LENGTH (lh_rows vs) - SUC j) = LENGTH vs + j`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[EL_MAP; LH_REVERSE_AT]]);;
