let LH_WR_POSTULATES = prove
 (`!k:num->A->bool raw cap l. lh_wr_history lh_catalog cap [] l ==>
    (lh_ax k raw (lh_concrete_handler k) [] (lh_initial k) (MAP lh_wr_record l) <=>
     lh_wr_tests k raw l)`,
  REWRITE_TAC[LH_WR_TESTS; LH_WR_TABLE; LH_PREFIX_TABLE] THEN
  MESON_TAC[LH_WR_AX]);;

let LH_WR_RETAIN = prove
 (`!k:num->A->bool raw top l.
    oc_sizes k /\ lh_program lh_catalog top [] (MAP lh_wr_record l) /\
    lh_ax k raw (lh_concrete_handler k) [] (lh_initial k) (MAP lh_wr_record l)
    ==> !xs ys. l = APPEND xs ys ==>
        lh_history_inv k raw top (MAP lh_wr_record xs) (lh_wr_run [] xs) (lh_wr_table k raw xs) /\
        lh_interpretation k (lh_wr_run [] xs) (lh_wr_table k raw xs) /\
        lh_agrees (lh_vocab (lh_wr_run [] xs)) (lh_wr_table k raw xs) (lh_wr_table k raw l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_FACTS)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`MAP lh_wr_record xs`; `MAP lh_wr_record ys`]) THEN
  ASM_REWRITE_TAC[MAP_APPEND; LH_WR_PREFIX; LH_WR_TABLE] THEN
  MESON_TAC[LH_HISTORY_COROLLARIES]);;

let LH_FULL_HISTORY = prove
 (`!k:num->A->bool raw cap l.
    oc_sizes k /\ lh_wr_history lh_catalog cap [] l /\ lh_wr_tests k raw l
    ==> lh_interpretation k (lh_wr_run [] l) (lh_wr_table k raw l) /\
        (?b. cap <= b /\ !top. b <= top ==>
          !xs ys. l = APPEND xs ys ==>
            lh_history_inv k raw top (MAP lh_wr_record xs) (lh_wr_run [] xs) (lh_wr_table k raw xs) /\
            lh_interpretation k (lh_wr_run [] xs) (lh_wr_table k raw xs) /\
            lh_agrees (lh_vocab (lh_wr_run [] xs)) (lh_wr_table k raw xs) (lh_wr_table k raw l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_SOURCE_COVERAGE) THEN
  DISCH_THEN(CHOOSE_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
    `lh_ax (k:num->A->bool) raw (lh_concrete_handler k) [] (lh_initial k)
           (MAP lh_wr_record l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_WR_POSTULATES]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`; `raw:lh_symbol->A`; `b:num`;
     `MAP lh_wr_record l`] LH_INV_AT_END) THEN
    REWRITE_TAC[LH_WR_TABLE; LH_WR_PREFIX] THEN ASM_MESON_TAC[LH_HISTORY_COROLLARIES; LE_REFL];
    EXISTS_TAC `b:num` THEN ASM_MESON_TAC[LH_WR_RETAIN]]);;

let LH_WR_EQUATION = prove
 (`!k:num->A->bool raw cap l m r g x y a d.
    let w = lh_wr_table k raw l in
    oc_sizes k /\ lh_wr_history lh_catalog cap [] l /\ lh_wr_tests k raw l /\
    lh_derives (lh_wr_run [] l) m r cap (lh_eq g x y a) /\ lh_fits k w r g d
    ==> lh_eval k w r d x = lh_eval k w r d y /\
        lh_eval k w r d x IN lh_el k (lh_eval k w r d a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `raw:lh_symbol->A`; `cap:num`;
     `l:(lh_tx#lh_item list#(num->num)list)list`] LH_FULL_HISTORY) THEN
  ASM_REWRITE_TAC[LH_INTERPRETATION] THEN DISCH_THEN
    (MATCH_MP_TAC o el 2 o CONJUNCTS o CONJUNCT1) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `cap:num`; `g:lh_entry list`] THEN ASM_REWRITE_TAC[]);;

let LH_WR_USUAL = prove
 (`!k:num->A->bool base cap l.
    let records = MAP lh_wr_record l in
    let raw = lh_usual_raw k base records in
    oc_sizes k /\ lh_wr_history lh_catalog cap [] l /\
       (lh_only_usual records \/ lh_other_tests k base records)
    ==> lh_interpretation k (lh_wr_run [] l) (lh_wr_table k raw l)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_WR_PROGRAM) THEN REWRITE_TAC[LH_WR_EVENT] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` (MP_TAC o SPEC `b:num`)) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `b:num`; `MAP lh_wr_record l`; `base:lh_symbol->A`]
     LH_CHECKED_INTERPRETATION) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_WR_PREFIX; LH_WR_TABLE] THEN SIMP_TAC[]);;
