let LH_GROUND_SOUND = prove
 (`!k:num->A->bool. oc_sizes k ==>
    (!raw cap l. lh_wr_history lh_catalog cap [] l /\ lh_wr_tests k raw l ==>
       let w = lh_wr_table k raw l in
       lh_interpretation k (lh_wr_run [] l) w /\
       (!xs ys. l = APPEND xs ys ==>
          lh_interpretation k (lh_wr_run [] xs) (lh_wr_table k raw xs) /\
          lh_agrees (lh_vocab (lh_wr_run [] xs)) (lh_wr_table k raw xs) w) /\
       (!m r n g x y a d.
          lh_derives (lh_wr_run [] l) m r n (lh_eq g x y a) /\ lh_fits k w r g d
          ==> lh_eval k w r d x = lh_eval k w r d y /\
              lh_eval k w r d x IN lh_el k (lh_eval k w r d a)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `raw:lh_symbol->A`; `cap:num`;
      `l:(lh_tx#lh_item list#(num->num)list)list`] LH_FULL_HISTORY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `b:num` (MP_TAC o SPEC `b:num` o CONJUNCT2))) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_INTERPRETATION]) THEN
    MESON_TAC[]]);;

let LH_POLYMORPHIC_SOUND = prove
 (`!k:num->A->bool. oc_sizes k ==>
    (!txs m g x y a.
       (!s. lh_fs s ==> ?b. !cap. b <= cap ==> ?l. lh_claim_at txs m s g x y a cap l)
       ==> !r. ?l b. ALL (\d. ALL lh_fs (SND(SND d))) l /\
          (!cap. b <= cap ==> lh_claim_at txs m r g x y a cap l) /\
          (!raw. lh_wr_tests k raw l ==>
             let w = lh_wr_table k raw l in
             lh_interpretation k (lh_wr_run [] l) w /\
             !d. lh_fits k w r g d ==>
                 lh_eval k w r d x = lh_eval k w r d y /\
                 lh_eval k w r d x IN lh_el k (lh_eval k w r d a)))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_POLY_CLAIM; LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  X_GEN_TAC `r:num->num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `r:num->num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(lh_tx#lh_item list#(num->num)list)list`
    (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`l:(lh_tx#lh_item list#(num->num)list)list`; `b:num`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `raw:lh_symbol->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:num`) THEN REWRITE_TAC[LE_REFL; LH_CLAIM_AT] THEN
  STRIP_TAC THEN MP_TAC(ISPECL [`k:num->A->bool`; `raw:lh_symbol->A`; `b:num`;
    `l:(lh_tx#lh_item list#(num->num)list)list`] LH_FULL_HISTORY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WR_EQUATION) THEN
  MAP_EVERY EXISTS_TAC [`b:num`; `m:num`; `g:lh_entry list`] THEN ASM_REWRITE_TAC[]);;

let LH_UNIFORM_SOUND = prove
 (`!k:num->A->bool. oc_sizes k ==>
    (!raw cap l. lh_wr_history lh_catalog cap [] l /\ lh_wr_tests k raw l ==>
       let w = lh_wr_table k raw l in
       lh_interpretation k (lh_wr_run [] l) w /\
       (!xs ys. l = APPEND xs ys ==>
          lh_interpretation k (lh_wr_run [] xs) (lh_wr_table k raw xs) /\
          lh_agrees (lh_vocab (lh_wr_run [] xs)) (lh_wr_table k raw xs) w) /\
       (!m r n g x y a d.
          lh_derives (lh_wr_run [] l) m r n (lh_eq g x y a) /\ lh_fits k w r g d
          ==> lh_eval k w r d x = lh_eval k w r d y /\
              lh_eval k w r d x IN lh_el k (lh_eval k w r d a))) /\
    (!txs m g x y a.
       (!s. lh_fs s ==> ?b. !cap. b <= cap ==> ?l. lh_claim_at txs m s g x y a cap l)
       ==> !r. ?l b. ALL (\d. ALL lh_fs (SND(SND d))) l /\
          (!cap. b <= cap ==> lh_claim_at txs m r g x y a cap l) /\
          (!raw. lh_wr_tests k raw l ==>
             let w = lh_wr_table k raw l in
             lh_interpretation k (lh_wr_run [] l) w /\
             !d. lh_fits k w r g d ==>
                 lh_eval k w r d x = lh_eval k w r d y /\
                 lh_eval k w r d x IN lh_el k (lh_eval k w r d a))) /\
    (!base cap l. lh_wr_history lh_catalog cap [] l /\
        (lh_only_usual (MAP lh_wr_record l) \/ lh_other_tests k base (MAP lh_wr_record l))
        ==> lh_interpretation k (lh_wr_run [] l)
              (lh_wr_table k (lh_usual_raw k base (MAP lh_wr_record l)) l))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP LH_GROUND_SOUND);
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP LH_POLYMORPHIC_SOUND);
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC
      (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WR_USUAL) THEN
    EXISTS_TAC `cap:num` THEN ASM_REWRITE_TAC[]]);;
