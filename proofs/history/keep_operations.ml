let LH_KEEP_OPERATIONS = prove
 (`!k:num->A->bool w e v out op.
    lh_has_arithmetic k w e /\ lh_agrees (lh_vocab e) w v /\
    ~MEM op lh_ops /\ ~MEM op lh_nat_roles /\ ~MEM op lh_bool_roles /\
    (!p. ~(p = op) ==> !i. MEM (lh_roleof p i) out <=> MEM (lh_roleof p i) e) /\
    (!en. lh_numbers k v out en /\ lh_present out lh_text_roles ==> lh_strings k v out en)
    ==> lh_has_arithmetic k v out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!p. ~(p = op) ==> lh_id_of out p = lh_id_of e p) /\
    (!ps. ~MEM op ps ==> (lh_present out ps <=> lh_present e ps))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[LH_ID_OF];
      REWRITE_TAC[LH_PRESENT_EXISTS] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_HAS_ARITHMETIC]) THEN
  SUBGOAL_THEN `!p. ~(p = op) ==> lh_val (v:lh_symbol->A list->A) out p = lh_val v e p`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LH_VAL]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_HAS_ARITHMETIC] THEN CONJ_TAC THENL
   [DISCH_TAC THEN FIRST_ASSUM(X_CHOOSE_TAC `bt:bool->A` o
      C MATCH_MP (ASSUME `lh_present e lh_bool_roles`)) THEN
    EXISTS_TAC `bt:bool->A` THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_VAL_AGREE o CONJ (SPEC `e:lh_item list` LH_PRIM_VOCAB)) THEN
    UNDISCH_TAC `lh_present e lh_bool_roles` THEN
    UNDISCH_TAC `~MEM op lh_bool_roles` THEN
    REWRITE_TAC[LH_BOOL_ROLES;LH_PRESENT;ALL;MEM;DE_MORGAN_THM] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (ASSUME_TAC o MATCH_MP (MESON[] `~(x:lh_role = y) ==> ~(y = x)`))) THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_BOOLEANS]) THEN
    ASM_SIMP_TAC[LH_BOOLEANS;LH_PRESENT;ALL];
    DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `lh_present e lh_nat_roles`)) THEN
  SUBGOAL_THEN `lh_operations (k:num->A->bool) v e en bt` MP_TAC THENL
   [MATCH_MP_TAC LH_OPS_AGREE THEN MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`lh_vocab e`] THEN
    ASM_REWRITE_TAC[LH_PRIM_VOCAB]; ALL_TAC] THEN
  REWRITE_TAC[LH_OPERATIONS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_numbers (k:num->A->bool) v out en /\
    (lh_present out lh_bool_roles ==> lh_booleans k v out bt)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_NUMBERS]) THEN
    UNDISCH_TAC `lh_present e lh_bool_roles ==> lh_booleans (k:num->A->bool) v e bt` THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~MEM op lh_nat_roles` THEN UNDISCH_TAC `~MEM op lh_bool_roles` THEN
    REWRITE_TAC[LH_NAT_ROLES;LH_BOOL_ROLES;MEM;DE_MORGAN_THM] THEN
    REPLICATE_TAC 2 (DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (ASSUME_TAC o MATCH_MP (MESON[] `~(x:lh_role = y) ==> ~(y = x)`)))) THEN
    ASM_SIMP_TAC[LH_NUMBERS;LH_BOOLEANS] THEN MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`en:num->A`;`bt:bool->A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [X_GEN_TAC `p:lh_role` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p:lh_role = op) /\ lh_present e [p]` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[MEM]; ASM_SIMP_TAC[]];
    ASM_MESON_TAC[]]);;
