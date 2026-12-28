(* One and the same system handles all majors. The independent row
   clause below starts from the constructor prefix alone. *)
let LH_TWO_INSTALLED_PEERS = prove
 (`!k:num->A->bool D w s m r cap.
    oc_sizes k /\ lh_two_fibres k D /\ lh_two_values k D w
    ==> lh_installed_peers k w (lh_permit s lh_two_out) m r cap`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_INSTALLED_PEERS; LET_DEF; LET_END_DEF] THEN
  X_GEN_TAC `d:num->A` THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `js:lh_term list`
    (X_CHOOSE_THEN `z:lh_term` (X_CHOOSE_THEN `t:lh_term`
      (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP LH_TWO_SITE) ASSUME_TAC))))) THEN
  let take x y = X_CHOOSE_THEN x (X_CHOOSE_THEN y SUBST_ALL_TAC) in
  let rec names n = if n = 0 then
      CONJUNCTS_THEN2 (take `u:lh_term` `f:lh_term`) (take `x:lh_term` `y:lh_term`)
    else CONJUNCTS_THEN2 SUBST_ALL_TAC (names (n - 1)) in
  DISCH_THEN(names 8) THEN
  let supply = REWRITE_RULE[LET_DEF; LET_END_DEF] (ISPECL [`k:num->A->bool`;
    `D:A`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;`s:num->num`;
    `m:num`;`cap:num`] LH_TWO_SUPPLY) in
  MP_TAC(SPECL [`u:lh_term`;`f:lh_term`;`x:lh_term`;`y:lh_term`;`z:lh_term`;
    `t:lh_term`] supply) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EL; HD; LH_RECUR_ARGS; APPEND]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`lh_eval (k:num->A->bool) w r`;`d:num->A`;`{0}`;
    `lh_two_rows`;`\j:num. 0`;`\j:num. [lh_var 1;lh_var 0]`;
    `lh_two_output (k:num->A->bool) D`;
    `lh_two_pred (k:num->A->bool) (lh_eval k w r d u)`;
    `\j:num. lh_eval (k:num->A->bool) w r d f`] THEN
  REWRITE_TAC[GSYM LH_TWO_SYSTEM; GSYM LH_TWO_ACTION] THEN
  ASM_SIMP_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_METHODS] THEN
  let split = GEN_REWRITE_TAC I [IMP_CONJ] in
  let site = split THEN DISCH_THEN(fun th ->
    let facts = CONJUNCTS (MATCH_MP LH_TWO_SITE th) in
    SUBST1_TAC (el 5 facts) THEN
    X_CHOOSE_THEN `p:lh_term` (X_CHOOSE_THEN `q:lh_term` SUBST1_TAC) (el 9 facts)) in
  MP_TAC(ASSUME `lh_two_values (k:num->A->bool) D w`) THEN
  GEN_REWRITE_TAC LAND_CONV [LH_TWO_VALUES] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`ii:num`;`args:lh_term list`;`a:lh_term`;`ra:lh_term list`;
       `b:lh_term`] THEN site THEN split THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[EL; HD; LH_RUN_CALL; LH_RECUR_ARGS; APPEND; MAP] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`u:lh_term`;`f:lh_term`;`p:lh_term`;`q:lh_term`;`a:lh_term`;
      `b:lh_term`] supply) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_SOLUTION];
    REPEAT GEN_TAC THEN site THEN
    REWRITE_TAC[LH_ROW_AT; LH_TWO_LAYOUT; LENGTH; LT_SUC_LE; LE] THEN
    REWRITE_TAC[GSYM CONJ_ASSOC] THEN split THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[LH_TWO_LAYOUT; LH_ROW_ARGS; LET_DEF; LET_END_DEF; MAP; APPEND;
      REVERSE; EL; HD; TL; LENGTH; SUB_SUC; SUB_0; PAIR_EQ] THEN
    split THEN DISCH_TAC THEN REPLICATE_TAC 3 (split THEN DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[LH_K_GUARD; LH_TWO_VIEWS; HD; LH_LEVELS; LH_FIXED_ARGS;
      LH_SPEC; LH_OWNER; LH_TWO_FAMILY; LH_CTORS; LH_TWO_FIELDS; LH_ROW_CTOR;
      LH_ROWS; LH_ENUM; LH_CONCAT_MAP; ITLIST; list_of_seq; I_THM; APPEND;
      EL; FST; SND; LENGTH; MAP; LH_HEIGHT; LH_LEQUIV; LH_LEVAL; NOT_SUC;
      LH_FIELDS; LH_RESULTS; LH_NAME; LH_CNAME; MAP_EQ_NIL; LH_TWO_LIST] THEN
    split THEN DISCH_THEN(fun th -> SUBST1_TAC(MATCH_MP
      (prove(`!vs:lh_level list. ALL2 lh_lequiv vs [] ==> vs = []`,
        LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2])) th)) THEN
    split THEN DISCH_THEN SUBST1_TAC THEN
    split THEN DISCH_THEN(X_CHOOSE_THEN `a1:lh_term` (X_CHOOSE_THEN `a2:lh_term` SUBST1_TAC)) THEN
    REWRITE_TAC[o_THM; LH_INST; LH_MAP_LEVELS; LH_OPEN_MANY; LH_SUB;
      LH_FEED; LH_PUSH; ARITH_RULE `1 = SUC 0`; APPEND; MAP] THEN
    split THEN DISCH_TAC THEN REPLICATE_TAC 3 (split THEN DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[GSYM (ARITH_RULE `1 = SUC 0`)] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`s:num->num`;
      `m:num`;`r:num->num`;`cap:num`;`d:num->A`;`1`;`a1:lh_term`;`a2:lh_term`;
      `t':lh_term`] LH_TWO_PLAIN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`lh_two_shape (k:num->A->bool) (lh_eval k w r d a1)
       (lh_eval k w r d a2)`;`I:A->A`] THEN
    ASM_SIMP_TAC[LH_RUN_CALL; MAP; LH_TWO_CTOR_LAWS;
      REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_SHAPE_LAWS]]);;
