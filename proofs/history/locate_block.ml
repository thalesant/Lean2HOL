(* Trace a registered block to its introducing record and its prefix. *)
let LH_BLOCK_REGISTER = prove
 (`!m gs vs packs n fs nr.
    MEM (lh_block n fs nr) (lh_block_items m gs vs packs)
    ==> n = m /\ fs = gs`,
  REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_SKELETON_ITEMS;
              LH_MEM_FLAT; distinctness "lh_item"; injectivity "lh_item"] THEN
  MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"]);;

let LH_BLOCK_TX = prove
 (`!tx catalog e r cap items n fs nr.
    lh_transaction catalog e r cap tx (APPEND e items) /\
    MEM (lh_block n fs nr) items
    ==> ?ks hits wide vs packs. tx = lh_inductives n fs ks hits wide vs packs`,
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; LH_DESIGNATE; APPEND_LCANCEL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [ALL_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SPLIT) MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LH_BLOCK_REGISTER) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC (CONJUNCT2 th) THEN STRIP_ASSUME_TAC (CONJUNCT1 th)) THEN
  ASM_REWRITE_TAC[MEM; distinctness "lh_item"] THEN
  MESON_TAC[LH_BODY_ITEMS; LH_ROLE_ITEMS; distinctness "lh_item"]);;

let LH_RECORD_ITEMS = prove
 (`!cap e a t.
    lh_step_check lh_catalog cap e a /\ MEM t (lh_contribution a) /\
    (!c ns. ~(t = lh_checked c ns))
    ==> MEM t (FST (SND a))`,
  REWRITE_TAC[LH_CONTRIBUTION; MEM_APPEND; LH_MEM_FLAT; I_THM] THEN
  MESON_TAC[LH_ROW_BACKING; LH_GRANT_ITEM]);;

let LH_RECORD_BLOCK = prove
 (`!cap e a n fs nr.
    lh_step_check lh_catalog cap e a /\ MEM (lh_block n fs nr) (lh_contribution a)
    ==> ?ks hits wide vs packs. FST a = lh_inductives n fs ks hits wide vs packs`,
  MESON_TAC[LH_RECORD_ITEMS; distinctness "lh_item"; LH_BACKING_EXISTS;
            LH_BACKS; LH_BLOCK_TX]);;

let LH_LOCATE_BLOCK = prove
 (`!l e n fs nr.
    MEM (lh_block n fs nr) (lh_record_run e l)
    ==> MEM (lh_block n fs nr) e \/
        ?xs a ys. l = APPEND xs (CONS a ys) /\ MEM (lh_block n fs nr) (lh_contribution a)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_RECORD_RUN] THENL [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (DISJ_CASES_THEN ASSUME_TAC) STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[]; DISJ2_TAC THEN EXISTS_TAC `[]:(lh_tx#lh_item list#(lh_item list)list)list`;
    DISJ2_TAC THEN EXISTS_TAC `CONS (h:lh_tx#lh_item list#(lh_item list)list) xs`] THEN
  REWRITE_TAC[APPEND] THEN ASM_MESON_TAC[]);;

let LH_REQUEST_PREFIX = prove
 (`!xs a ys cap.
    lh_program lh_catalog cap [] (APPEND xs (CONS a ys))
    ==> let old = lh_record_run [] xs in
        lh_prepared old /\ lh_indexed old /\ lh_step_check lh_catalog cap old a /\
        lh_same_keys (lh_record_out old a) (lh_record_run [] (APPEND xs (CONS a ys)))`,
  REWRITE_TAC[LH_PROGRAM_APPEND; LH_PROGRAM; LH_RECORD_RUN; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_prepared [] /\ lh_indexed []` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LH_INDEXED; MEM; LH_PREPARED; LH_REGISTER; LH_LISTED; LH_BOUND_NAMES;
      LH_ENV_SUPPORT; LH_EXPORT]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_prepared (lh_record_run [] xs) /\ lh_indexed (lh_record_run [] xs)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_ALL_KEYS]; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC LH_KEYS_RUN THEN MAP_EVERY EXISTS_TAC [`lh_catalog`;`cap:num`] THEN
  ASM_MESON_TAC[LH_RECORD_STEP; LH_TX_CHAIN]);;
