let LH_KEEP_BOOLEANS = prove
 (`!k:num->A->bool w v e out.
    lh_has_arithmetic k w e /\ lh_prior_uses k v out /\ lh_agrees (lh_vocab e) w v /\
    (!op c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e)
    ==> lh_has_arithmetic k v out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_HAS_ARITHMETIC] THEN CONJ_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_UNCHANGED_ROLES) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_HAS_ARITHMETIC]) THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `lh_present e lh_bool_roles` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `bt:bool->A`) THEN EXISTS_TAC `bt:bool->A` THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_BOOLEANS]) THEN
    ASM_REWRITE_TAC[LH_BOOLEANS; LH_VAL] THEN REWRITE_TAC[GSYM LH_VAL] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_VAL_AGREE o CONJ (SPEC `e:lh_item list` LH_PRIM_VOCAB)) THEN
    UNDISCH_TAC `lh_present e lh_bool_roles` THEN REWRITE_TAC[LH_BOOL_ROLES; LH_PRESENT; ALL] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LH_PRESENT; ALL];
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o SPECL [`0`;`\i:num. 0`;`0`] o GEN_REWRITE_RULE I [LH_PRIOR_USES]) THEN
    SIMP_TAC[LH_PRIMITIVES_READY]]);;

let LH_ARITHMETIC_PREFIX = new_definition
 `lh_arithmetic_prefix (k:num->A->bool) raw handler limit l <=>
    lh_realized_prefix k raw handler limit l /\
    lh_has_arithmetic k (lh_prefix_table k raw handler l) (lh_record_run [] l)`;;

let LH_ARITHMETIC_EMPTY = prove
 (`!k:num->A->bool raw handler limit.
    oc_sizes k ==> lh_arithmetic_prefix k raw handler limit []`,
  REWRITE_TAC[LH_ARITHMETIC_PREFIX; LH_HAS_ARITHMETIC; LH_RECORD_RUN; LH_PRESENT;
    LH_NAT_ROLES; LH_BOOL_ROLES; ALL; MEM; LH_REALIZED_PREFIX] THEN
  MESON_TAC[LH_INITIAL_PREFIX_FACTS]);;

let LH_ARITHMETIC_KEEP = prove
 (`!k:num->A->bool raw handler limit l a.
    let e = lh_record_run [] l in
    lh_arithmetic_prefix k raw handler limit l /\
    lh_realized_prefix k raw handler limit (APPEND l [a]) /\
    (!op c. MEM (lh_roleof op c) (lh_record_out e a) <=> MEM (lh_roleof op c) e)
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [a])`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_ARITHMETIC_PREFIX] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o MATCH_MP LH_READY_PREFIX o
    CONJUNCT1 o GEN_REWRITE_RULE I [LH_REALIZED_PREFIX]) THEN
  MATCH_MP_TAC LH_KEEP_BOOLEANS THEN
  MAP_EVERY EXISTS_TAC [`lh_prefix_table (k:num->A->bool) raw handler l`;`lh_record_run [] l`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [FIRST_ASSUM(ACCEPT_TAC o el 5 o CONJUNCTS o
      MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_REALIZED_HERE));
    ASM_REWRITE_TAC[LH_PROGRAM_APPEND; LH_RECORD_RUN]]);;

let LH_DESIGNATED_STEP = prove
 (`!k:num->A->bool raw next limit l a ks cs.
    let handler = lh_block_handler k next in
    let w = lh_prefix_table k raw handler l and e = lh_record_run [] l in
    lh_arithmetic_prefix k raw handler limit l /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_designation ks cs /\
    next e w a = lh_role_update k e w a
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [a])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_ARITHMETIC_PREFIX] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`;
    `limit:num`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;
    `a:lh_tx#lh_item list#(lh_item list)list`;`ks:lh_role list`;`cs:num list`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_ASSIGNED_ROLES)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~lh_inductive_record a` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LH_INDUCTIVE_RECORD; distinctness "lh_tx"]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_DESIGNATION_ADVANCE) THEN
    MAP_EVERY EXISTS_TAC [`ks:lh_role list`;`cs:num list`] THEN
    ASM_SIMP_TAC[LH_ADVANCE; LH_DECIDE; LH_HANDLER_OTHER];
    RULE_ASSUM_TAC(REWRITE_RULE[LH_PREFIX_TABLE]) THEN
    ASM_SIMP_TAC[LH_PREFIX_TABLE; LH_PROGRAM_APPEND; LH_FOLD_APPEND; LH_RECORD_RUN;
      LH_BUILD; LH_ADVANCE; LH_DECIDE; LH_HANDLER_OTHER]]);;
