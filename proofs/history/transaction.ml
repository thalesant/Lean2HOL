let LH_PUBLISH_ONE = prove
 (`!e r cap c n a b items. lh_prepared e /\ lh_ordinary_ok e r cap c n a b /\
    (items = CONS (lh_sig c n a) (lh_public_body c n b) \/
     ?op. items = CONS (lh_sig c n a) (CONS (lh_roleof op c) (lh_public_body c n b)))
   ==> lh_fresh_batch e items /\ lh_indexed items /\ lh_read_batch e items r`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!t. MEM t (lh_public_body c n b) <=> ?u. b = lh_open_def u /\ t = lh_delta c n u`
  ASSUME_TAC THENL
   [SPEC_TAC(`b:lh_body`,`b:lh_body`) THEN MATCH_MP_TAC LH_BODY_INDUCT THEN
    REWRITE_TAC[LH_PUBLIC_BODY; MEM; injectivity "lh_body"; distinctness "lh_body"] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`r:num->num`;`cap:num`;`c:num`;
                `n:num`;`a:lh_term`;`b:lh_body`] LH_ORDINARY_KEYS) THEN
  ASM_REWRITE_TAC[LH_FRESH_BATCH; LH_INDEXED; LH_READ_BATCH; MEM_APPEND; MEM;
    distinctness "lh_item"; injectivity "lh_item"] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_ORDINARY_OK]) THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_MESON_TAC[LH_VOCAB_APPEND; LH_READS_MONO]);;

let LH_PUBLISH_ROLES = prove
 (`!e ks cs items r. lh_indexed e /\ lh_designate e ks cs (APPEND e items)
    ==> lh_fresh_batch e items /\ lh_indexed items /\ lh_read_batch e items r`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_DESIGNATION_NAMES) THEN
  REWRITE_TAC[LH_FRESH_BATCH; LH_READ_BATCH; LH_INDEXED; LH_NAMED; MEM_APPEND] THEN
  MESON_TAC[distinctness "lh_item"]);;

let LH_TX_SUPPORT = prove
 (`!tx catalog e s cap items. lh_prepared e /\ lh_indexed e /\
     lh_transaction catalog e s cap tx (APPEND e items)
     ==> lh_fresh_batch e items /\ lh_indexed items /\ lh_read_batch e items s`,
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; APPEND_LCANCEL] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[LH_PUBLISH_ONE];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_MESON_TAC[LH_BLOCK_SUPPORT; LH_INDEX_BLOCK; LH_INSTALL_SPLIT];
    MESON_TAC[LH_PUBLISH_ROLES];
    MESON_TAC[LH_PUBLISH_ONE]]);;

let LH_TX_CHAIN = prove
 (`!catalog r cap e tx more out. lh_prepared e /\ lh_indexed e /\
    lh_extend catalog r cap e tx more out ==> lh_prepared out /\ lh_indexed out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_register out` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_REGISTER_EXTEND; LH_PREPARED]; ALL_TAC] THEN
  UNDISCH_TAC `lh_extend catalog r cap e tx more out` THEN
  REWRITE_TAC[LH_EXTEND; GSYM LH_BATCH_OUT; GSYM ALL_MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_fresh_batch e items /\ lh_indexed items /\
      ALL (lh_read_batch e items) (CONS r more)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[LH_TX_SUPPORT; MEM]; ALL_TAC] THEN
  REWRITE_TAC[LH_PREPARED] THEN ASM_MESON_TAC[LH_BATCH_BOUND; LH_PREPARED;
    LH_BATCH_SUPPORT; LH_INDEX_MORE]);;

let LH_ALL_KEYS = prove
 (`!l catalog cap e. lh_program catalog cap e l /\ lh_prepared e /\ lh_indexed e ==>
    lh_prepared (lh_record_run e l) /\ lh_indexed (lh_record_run e l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROGRAM; LH_RECORD_RUN] THEN
  ASM_MESON_TAC[LH_RECORD_STEP; LH_TX_CHAIN]);;

let LH_HISTORY_KEYS = prove
 (`!ds catalog r cap e. lh_admitted catalog r cap ds e
    ==> lh_prepared e /\ lh_indexed e /\
        (!j s. MEM j (lh_manifest e) ==> lh_supported (lh_vocab e) s j) /\
        (!m s b. lh_known e s (lh_derives e m s b))`,
  REWRITE_TAC[LH_ADMITTED; LH_ARCHIVE_EXACT; LH_MANIFEST_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_prepared [] /\ lh_indexed []` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LH_INDEXED; MEM; LH_PREPARED; LH_REGISTER; LH_LISTED; LH_BOUND_NAMES;
      LH_ENV_SUPPORT; LH_EXPORT]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_prepared e /\ lh_indexed e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_ALL_KEYS; LH_ARCHIVE_CHECK];
    ASM_MESON_TAC[LH_PREPARED; LH_ENV_SUPPORT; LH_REGISTER_LAWS; LH_REGISTER;
                  LH_DERIVATION_SUPPORT]]);;
