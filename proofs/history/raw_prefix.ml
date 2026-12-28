let LH_POST_KEY = new_definition
 `lh_post_key (a:lh_tx#lh_item list#(lh_item list)list) z <=>
    ?c n t ns. FST a = lh_ordinary c n t lh_postulate /\
      MEM (lh_checked c ns) (lh_contribution a) /\ z = lh_global c ns`;;

let LH_RAW_AGREEMENT = new_definition
 `lh_raw_agreement l (raw:lh_symbol->A) alt <=>
    !a z. MEM a l /\ lh_post_key a z ==> raw z = alt z`;;

let LH_RAW_AT_STEP = prove
 (`!k:num->A->bool raw alt handler e w a.
    (!z. lh_post_key a z ==> raw z = alt z)
    ==> lh_advance k raw handler e w a = lh_advance k alt handler e w a /\
        (lh_raw_test k w raw (lh_contribution a) (FST a) <=>
         lh_raw_test k w alt (lh_contribution a) (FST a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_POST_KEY] THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_ADVANCE] THEN
    STRIP_ASSUME_TAC(SPEC `FST (a:lh_tx#lh_item list#(lh_item list)list)` (cases "lh_tx")) THEN
    ASM_REWRITE_TAC[LH_DECIDE] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN MATCH_MP_TAC LH_SYMBOL_INDUCT THEN
    REWRITE_TAC[LH_UPDATE] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN
    STRIP_ASSUME_TAC(SPEC `a3:lh_body` (cases "lh_body")) THEN
    ASM_REWRITE_TAC[LH_AT_BODY] THEN ASM_MESON_TAC[];
    REWRITE_TAC[LH_RAW_TEST] THEN ASM_MESON_TAC[]]);;

let LH_RAW_AGREE_CONS = prove
 (`!a l raw:lh_symbol->A alt.
    lh_raw_agreement (CONS a l) raw alt <=>
    (!z. lh_post_key a z ==> raw z = alt z) /\ lh_raw_agreement l raw alt`,
  REWRITE_TAC[LH_RAW_AGREEMENT; MEM] THEN MESON_TAC[]);;

let LH_RAW_PREFIX = prove
 (`!l k:num->A->bool raw alt handler e w.
    lh_raw_agreement l raw alt ==>
    lh_build k raw handler e w l = lh_build k alt handler e w l /\
    (lh_ax k raw handler e w l <=> lh_ax k alt handler e w l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_AX;LH_BUILD;LH_RAW_AGREE_CONS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`alt:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`;
    `e:lh_item list`;`w:lh_symbol->A list->A`;`h:lh_tx#lh_item list#(lh_item list)list`] LH_RAW_AT_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let LH_POST_SIGNATURE = prove
 (`!catalog cap e a c ns. lh_step_check catalog cap e a /\ lh_post_key a (lh_global c ns)
    ==> (?n t. MEM (lh_sig c n t) (lh_record_out e a)) /\
        (!n t. ~MEM (lh_sig c n t) e)`,
  REWRITE_TAC[LH_POST_KEY;injectivity "lh_symbol"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LH_RECORD_STEP) THEN
  ASM_REWRITE_TAC[LH_ORDINARY_EXTEND; ALL; LH_ORDINARY_OK; LH_FRESH; MEM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MEM_APPEND; LH_PAGES_INFO] THEN ASM_MESON_TAC[]);;

let LH_POST_FRESH = prove
 (`!l catalog cap e c ns. lh_program catalog cap e l /\
    (?a. MEM a l /\ lh_post_key a (lh_global c ns))
    ==> !n t. ~MEM (lh_sig c n t) e`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; LH_PROGRAM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_POST_SIGNATURE];
    FIRST_X_ASSUM(MP_TAC o SPECL [`catalog:lh_item list->lh_role->num->lh_term->bool`;
       `cap:num`;`lh_record_out e (h:lh_tx#lh_item list#(lh_item list)list)`;`c:num`;`ns:num list`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[LH_OUT_CONTRIBUTION;MEM_APPEND] THEN MESON_TAC[]]]);;

let LH_POST_DISJOINT = prove
 (`!catalog cap e a l. lh_program catalog cap e (CONS a l)
    ==> !b z. MEM b l /\ lh_post_key b z ==> ~lh_post_key a z`,
  REWRITE_TAC[LH_PROGRAM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV) [LH_POST_KEY] THEN STRIP_TAC THEN
  FIRST_ASSUM SUBST_ALL_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_POST_SIGNATURE o
     C CONJ (ASSUME `lh_post_key a (lh_global c ns)`)) THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;
     `catalog:lh_item list->lh_role->num->lh_term->bool`;`cap:num`;
     `lh_record_out e (a:lh_tx#lh_item list#(lh_item list)list)`;`c:num`;`ns:num list`] LH_POST_FRESH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN EXISTS_TAC `b:lh_tx#lh_item list#(lh_item list)list` THEN
    ASM_REWRITE_TAC[LH_POST_KEY] THEN ASM_MESON_TAC[]; MESON_TAC[]]);;
