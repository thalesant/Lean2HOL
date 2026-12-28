let LH_STATIC_ROLES = prove
 (`!e out. lh_static e out ==> lh_id_of out = lh_id_of e /\ lh_present out = lh_present e`,
  REWRITE_TAC[LH_STATIC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; LH_ID_OF; LH_PRESENT]);;

let LH_STATIC_PRIMITIVES = prove
 (`!e out. lh_static e out ==> lh_literal out = lh_literal e /\
      lh_numeric out = lh_numeric e /\ lh_qmajor out = lh_qmajor e`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LH_STATIC_ROLES) THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; LH_LITERAL; LH_CHARS; LH_NUMERIC; LH_OPEN_EQ; LH_ZERO_PAT;
     LH_SUC_PAT; LH_BINARY; LH_ARITH; LH_TRUTH; LH_DIGITS; LH_SUCCS; LH_SYM; LH_QMAJOR]);;

let LH_STATIC_QUOT = prove
 (`!e out m r cap p g x y a. lh_static e out /\ lh_bound_names e /\
    lh_quot_beta out m r cap p g x y a ==> lh_quot_beta e m r cap p g x y a`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP LH_STATIC_ROLES th) THEN
               STRIP_ASSUME_TAC(MATCH_MP LH_STATIC_PRIMITIVES th))
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[LH_QUOT_BETA] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:lh_level`;`a':lh_term`;`d:lh_term`;`b:lh_term`;`h:lh_term`;
                        `z:lh_term`;`w:lh_term`;`f:lh_term`;`q:lh_term`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_MESON_TAC[LH_STATIC_PREFIX; LH_QUOT_NAMES]);;

let LH_STATIC_SCHEMES = prove
 (`!k:num->A->bool w e out m r cap q.
    lh_static e out /\ lh_indexed e /\ lh_prepared e /\ lh_schemes k w e m r cap q ==>
    lh_schemes k w out m r cap q`,
  REWRITE_TAC[LH_SCHEMES; LH_FIELD_CONTRACT; LH_BLOCK_LAWS; LH_PRIMITIVE_LAWS; LH_PREPARED] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_STATIC_PRIMITIVES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_STATIC_FIELD];
    ASM_MESON_TAC[LH_STATIC_BETA; LH_STATIC_ETA; LH_STATIC_IOTA];
    ASM_MESON_TAC[LH_STATIC_QUOT]]);;

let LH_STATIC_USE = prove
 (`!k:num->A->bool w v e items m r cap.
   lh_static e (APPEND e items) /\ lh_indexed e /\ lh_live k e w /\
   lh_agrees (lh_vocab e) w v ==>
   lh_meets k v r (lh_use_req (lh_vocab (APPEND e items)) (APPEND e items) m cap)`,
  REWRITE_TAC[LH_LIVE; LH_REALIZATION; LH_MEETS; LH_STABLE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `u:lh_symbol->A list->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_agrees (lh_vocab e) (w:lh_symbol->A list->A) u` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_AGREES_TRANS THEN EXISTS_TAC `v:lh_symbol->A list->A` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_AGREES; SUBSET; LH_VOCAB_APPEND];
    ASM_MESON_TAC[LH_STATIC_SCHEMES]]);;

let LH_PLAIN_MIXED = prove
 (`!k:num->A->bool raw handler e w a catalog cap.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_step_check catalog cap e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\ lh_plain_record a ==>
    lh_agrees (lh_vocab e) w (lh_advance k raw handler e w a) /\
    lh_live k (lh_record_out e a) (lh_advance k raw handler e w a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`e:lh_item list`;`w:lh_symbol->A list->A`;
    `a:lh_tx#lh_item list#(lh_item list)list`;`catalog:lh_item list->lh_role->num->lh_term->bool`;
    `cap:num`] LH_PLAIN_STEP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_static e (lh_record_out e a)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_RECORD_STEP) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PLAIN]) THEN
    ASM_REWRITE_TAC[LH_ORDINARY_EXTEND; ALL; LH_ORDINARY_OK] THEN MESON_TAC[LH_PAGES_STATIC];
    ASM_REWRITE_TAC[LH_LIVE; LH_REALIZATION] THEN
    REWRITE_TAC[LH_OUT_CONTRIBUTION] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_OUT_CONTRIBUTION]) THEN ASM_MESON_TAC[LH_STATIC_USE]]);;
