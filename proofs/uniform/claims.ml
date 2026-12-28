(* The written transactions and judgment stay fixed. Independent
   checks, grants and their common ceiling can depend on the caller. *)
let LH_CLAIM_AT = new_definition
 `lh_claim_at txs m r g x y a cap l <=>
    MAP FST l = txs /\ lh_wr_history lh_catalog cap [] l /\
    lh_derives (lh_wr_run [] l) m r cap (lh_eq g x y a)`;;

let LH_CLAIM_RAISE = prove
 (`!txs m r g x y a cap l. lh_claim_at txs m r g x y a cap l ==>
      !top. cap <= top ==> lh_claim_at txs m r g x y a top l`,
  REWRITE_TAC[LH_CLAIM_AT] THEN MESON_TAC[LH_PROGRAM_CEILING]);;

let LH_CLAIM_FINITE = prove
 (`!txs m r g x y a cap l. lh_claim_at txs m r g x y a cap l ==>
    ALL (\b. ALL lh_fs (SND(SND b))) (MAP lh_fs_record l) /\
    lh_claim_at txs m r g x y a cap (MAP lh_fs_record l) /\
    lh_wr_run [] (MAP lh_fs_record l) = lh_wr_run [] l /\
    !k:num->A->bool raw.
      lh_wr_table k raw (MAP lh_fs_record l) = lh_wr_table k raw l /\
      (lh_wr_tests k raw (MAP lh_fs_record l) <=> lh_wr_tests k raw l)`,
  REWRITE_TAC[LH_CLAIM_AT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `l:(lh_tx#lh_item list#(num->num)list)list` LH_FINITE_WITNESSES) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GSYM LH_WR_PREFIX; LH_WR_TABLE] THEN
  ASM_REWRITE_TAC[LH_WR_PREFIX] THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `raw:lh_symbol->A`; `cap:num`]
         LH_WR_POSTULATES) THEN ASM_MESON_TAC[]);;

let LH_POLY_CLAIM = prove
 (`!txs m g x y a.
    (!s. lh_fs s ==> ?b. !cap. b <= cap ==> ?l. lh_claim_at txs m s g x y a cap l)
    <=> !r. ?l b. ALL (\d. ALL lh_fs (SND(SND d))) l /\
                  !cap. b <= cap ==> lh_claim_at txs m r g x y a cap l`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `r:num->num` THEN
    MP_TAC(SPECL [`m:num`; `r:num->num`] LH_SCOPED_CLAIM) THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num->num` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP (SPEC `s:num->num` th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` (MP_TAC o SPEC `b:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:(lh_tx#lh_item list#(num->num)list)list`
      (STRIP_ASSUME_TAC o MATCH_MP LH_CLAIM_FINITE)) THEN
    MAP_EVERY EXISTS_TAC [`MAP lh_fs_record l`; `b:num`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LH_CLAIM_RAISE THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_CLAIM_AT]) THEN
    ASM_REWRITE_TAC[LH_CLAIM_AT] THEN ASM_MESON_TAC[];
    MESON_TAC[]]);;
