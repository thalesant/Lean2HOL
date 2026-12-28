let LH_FLAT_BODY = prove
 (`!b c n. lh_concat_map lh_entry_names (lh_public_body c n b) = [] \/
           lh_concat_map lh_entry_names (lh_public_body c n b) = [c]`,
  MATCH_MP_TAC LH_BODY_INDUCT THEN REWRITE_TAC[LH_PUBLIC_BODY; LH_ENTRY_NAMES;
    LH_CONCAT_MAP; ITLIST; APPEND]);;

let LH_TX_ENTRY_NAMES = prove
 (`!tx e s cap items.
    lh_transaction lh_catalog e s cap tx (APPEND e items)
    ==> lh_fresh e (lh_concat_map lh_entry_names items)`,
  let empty = prove(`!e. lh_fresh e []`, REWRITE_TAC[LH_FRESH; PAIRWISE; MEM]) in
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; APPEND_LCANCEL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[LH_ORDINARY_OK] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[LH_FLAT_CONS; LH_ENTRY_NAMES; APPEND] THEN
    MP_TAC(SPECL [`a3:lh_body`; `a0:num`; `a1:num`] LH_FLAT_BODY) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[empty];
    MESON_TAC[LH_BLOCK_ENTRY_NAMES];
    REWRITE_TAC[LH_DESIGNATE; LH_BASE_DATA; APPEND_LCANCEL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[LH_NAT_ROLES; LH_BOOL_ROLES; MAP2; LH_CONCAT_MAP; ITLIST;
      LH_ENTRY_NAMES; distinctness "lh_role"; APPEND; empty];
    REWRITE_TAC[LH_ORDINARY_OK] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[LH_PUBLIC_BODY; LH_ENTRY_NAMES; LH_CONCAT_MAP; ITLIST;
        APPEND; APPEND_NIL] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[empty];
      SUBGOAL_THEN `~(a0 = lh_r_mk \/ a0 = lh_r_qind \/ a0 = lh_r_qlift)` ASSUME_TAC THENL
       [DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[LH_OPS; MEM; distinctness "lh_role"]) THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[LH_PUBLIC_BODY; LH_ENTRY_NAMES; LH_CONCAT_MAP; ITLIST; APPEND]]]]);;

let LH_STEP_ENTRY_NAMES = prove
 (`!e a cap. lh_step_check lh_catalog cap e a ==>
    lh_fresh e (lh_concat_map lh_entry_names (lh_contribution a))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_CONTRIBUTION; LH_FLAT_APPEND] THEN
  SUBGOAL_THEN `lh_concat_map lh_entry_names
     (lh_concat_map I (SND (SND (a:lh_tx#lh_item list#(lh_item list)list)))) = []`
    SUBST1_TAC THENL
   [MATCH_MP_TAC LH_FLAT_VOID THEN REWRITE_TAC[LH_MEM_FLAT; I_THM] THEN
    REPEAT STRIP_TAC THEN FIRST_ASSUM(fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ROW_BACKING o CONJ th)) THEN
    ASM_MESON_TAC[LH_GRANT_ITEM; LH_ENTRY_NAMES];
    FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
    REWRITE_TAC[APPEND_NIL] THEN ASM_MESON_TAC[LH_BACKS; LH_TX_ENTRY_NAMES]]);;

let LH_ENTRY_NAMED = prove
 (`!e c. lh_prepared e /\ lh_indexed e /\ MEM c (lh_concat_map lh_entry_names e)
         ==> lh_named e c`,
  REWRITE_TAC[LH_MEM_FLAT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t. MEM t e /\ MEM c (lh_entry_names t) ==> lh_named e c` MP_TAC THENL
   [MATCH_MP_TAC LH_ITEM_INDUCT THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_PREPARED; LH_INDEXED; LH_BOUND_NAMES; LH_NAMED]) THEN
    REWRITE_TAC[LH_ENTRY_NAMES; MEM; LH_NAMED] THEN REPEAT CONJ_TAC THEN
    REPEAT GEN_TAC THEN TRY COND_CASES_TAC THEN REWRITE_TAC[MEM] THEN ASM_MESON_TAC[];
    DISCH_THEN(MP_TAC o SPEC `x:lh_item`) THEN ASM_REWRITE_TAC[]]);;

let LH_ENTRY_DISTINCT_STEP = prove
 (`!e a cap. lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog cap e a /\
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names e)
    ==> PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names (lh_record_out e a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_FRESH] o MATCH_MP LH_STEP_ENTRY_NAMES) THEN
  ASM_REWRITE_TAC[LH_OUT_CONTRIBUTION; LH_FLAT_APPEND; PAIRWISE_APPEND] THEN
  ASM_MESON_TAC[LH_ENTRY_NAMED; LH_NAMED]);;

let LH_ENTRY_DISTINCT_RUN = prove
 (`!l cap e. lh_prepared e /\ lh_indexed e /\ lh_program lh_catalog cap e l /\
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names e)
    ==> PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names (lh_record_run e l))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROGRAM; LH_RECORD_RUN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `cap:num` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[LH_ENTRY_DISTINCT_STEP; LH_RECORD_STEP; LH_TX_CHAIN]);;

let LH_HISTORY_ENTRY_NAMES = prove
 (`!l cap. lh_program lh_catalog cap [] l
    ==> PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names (lh_record_run [] l))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_ENTRY_DISTINCT_RUN THEN
  EXISTS_TAC `cap:num` THEN ASM_REWRITE_TAC[LH_PREPARED; LH_INDEXED; LH_REGISTER;
    LH_LISTED; LH_BOUND_NAMES; LH_ENV_SUPPORT; LH_EXPORT; MEM; LH_CONCAT_MAP; ITLIST; PAIRWISE]);;
