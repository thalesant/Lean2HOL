let LH_PUBLIC_SCOPE = prove
 (`!b e r cap c n a j t. lh_ordinary_ok e r cap c n a b /\
    MEM (lh_delta c j t) (lh_public_body c n b) ==> lh_scope 0 t /\ lh_uscope j t`,
  MATCH_MP_TAC LH_BODY_INDUCT THEN
  REWRITE_TAC[LH_ORDINARY_OK; LH_BODY_OK; LH_HAS; LH_PUBLIC_BODY; MEM;
    injectivity "lh_item"] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_EQ_SUPPORT) THEN
  ASM_REWRITE_TAC[ALL; LH_SCOPED; LENGTH] THEN MESON_TAC[]);;

let LH_DELTA_TX_SCOPE = prove
 (`!tx e r cap items c j t. lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_delta c j t) items ==> lh_scope 0 t /\ lh_uscope j t`,
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; APPEND_LCANCEL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [ALL_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SPLIT) MP_TAC) THEN
    ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT; LH_SKELETON_ITEMS;
       distinctness "lh_item"] THEN MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"];
    REWRITE_TAC[LH_DESIGNATE; APPEND_LCANCEL] THEN MESON_TAC[LH_ROLE_ITEMS; distinctness "lh_item"];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) MP_TAC) THEN
  ASM_REWRITE_TAC[MEM; distinctness "lh_item"] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_BODY_ITEMS) THEN REWRITE_TAC[injectivity "lh_item"] THEN
  STRIP_TAC THEN ASM_MESON_TAC[LH_PUBLIC_SCOPE]);;

let LH_DELTA_PROGRAM_SCOPE = prove
 (`!l cap e. lh_program lh_catalog cap e l /\
    (!c j t. MEM (lh_delta c j t) e ==> lh_scope 0 t /\ lh_uscope j t)
    ==> !c j t. MEM (lh_delta c j t) (lh_record_run e l) ==> lh_scope 0 t /\ lh_uscope j t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROGRAM; LH_RECORD_RUN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `cap:num` THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN DISCH_THEN DISJ_CASES_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_BACKS]) THEN
  ASM_MESON_TAC[LH_DELTA_TX_SCOPE; LH_RECORD_ITEMS; distinctness "lh_item"]);;

let LH_DELTA_READS = prove
 (`!e m r cap c us a j b.
    lh_prepared e /\ lh_decl e m r cap c us a /\ MEM (lh_delta c j b) e ==>
    lh_reads (lh_vocab e) (lh_from_list (MAP (lh_leval r) us)) b`,
  REWRITE_TAC[LH_PREPARED; LH_DECL; LH_ARGUMENTS; LH_INSTANCE_OK] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_REGISTER]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_ENV_SUPPORT]) THEN
  DISCH_THEN(MP_TAC o SPECL [`lh_delta_req c (MAP (lh_leval r) us) b' b`;`r:num->num`]) THEN
  REWRITE_TAC[LH_SUPPORTED] THEN ANTS_TAC THENL
   [REWRITE_TAC[LH_EXPORT] THEN
    MAP_EVERY EXISTS_TAC [`c:num`;`n:num`;`b':lh_term`;`MAP (lh_leval r) us`] THEN
    ASM_REWRITE_TAC[LENGTH_MAP] THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`j:num`;`b:lh_term`] THEN ASM_REWRITE_TAC[];
    MESON_TAC[]]);;

let LH_DELTA_SUPPORT = prove
 (`!l bound m r cap c us a j b.
    let e = lh_record_run [] l in
    lh_program lh_catalog bound [] l /\ lh_decl e m r cap c us a /\
    MEM (lh_delta c j b) e ==>
    lh_scope 0 b /\ lh_uscope j b /\
    lh_reads (lh_vocab e) (lh_from_list (MAP (lh_leval r) us)) b`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`bound:num`;
                `[]:lh_item list`] LH_DELTA_PROGRAM_SCOPE) THEN
  ASM_REWRITE_TAC[MEM] THEN DISCH_THEN(MP_TAC o SPECL [`c:num`;`j:num`;`b:lh_term`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LH_DELTA_READS THEN
  MAP_EVERY EXISTS_TAC [`m:num`;`cap:num`;`c:num`;`a:lh_term`;`j:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`lh_catalog`;
    `bound:num`;`[]:lh_item list`] LH_ALL_KEYS) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LH_PREPARED; LH_INDEXED; LH_REGISTER; LH_LISTED; LH_ENV_SUPPORT;
      LH_BOUND_NAMES; LH_EXPORT; MEM]; MESON_TAC[]]);;
