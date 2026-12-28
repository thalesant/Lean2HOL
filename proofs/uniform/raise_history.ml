let LH_RAISE_STEP_CHECK = prove
 (`!cap top. cap <= top ==>
    !catalog e a.
    lh_step_check catalog cap e a
    ==> lh_step_check catalog top e a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_STEP_CHECK; LH_PAYLOAD; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_RAISE_TRANSACTION]);;

let LH_RAISE_WR_STEP = prove
 (`!cap top. cap <= top ==>
    !catalog e a.
    lh_wr_step catalog cap e a
    ==> lh_wr_step catalog top e a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_WR_STEP; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_RAISE_SUBMITTED_TX]);;

let LH_RAISE_PROGRAM = prove
 (`!cap top. cap <= top ==>
    !l catalog e.
    lh_program catalog cap e l
    ==> lh_program catalog top e l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_PROGRAM; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_RAISE_STEP_CHECK]);;

let LH_RAISE_WR_HISTORY = prove
 (`!cap top. cap <= top ==>
    !l catalog e.
    lh_wr_history catalog cap e l
    ==> lh_wr_history catalog top e l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_WR_HISTORY; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_RAISE_WR_STEP]);;

let LH_RAISE_WR_VALIDATIONS = prove
 (`!cap top. cap <= top ==>
    !ds catalog e.
    lh_wr_validations catalog cap e ds
    ==> lh_wr_validations catalog top e ds`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_WR_VALIDATIONS; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_RAISE_SUBMITTED_TX]);;

let LH_RAISE_ARCHIVE = prove
 (`!cap top. cap <= top ==>
    !ds catalog r e l.
    lh_archive catalog r cap e ds l
    ==> lh_archive catalog r top e ds l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_ARCHIVE; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_RAISE_TRANSACTION]);;

(* No schedule, expansion, chosen instance or comparison is replaced.
   This holds from the original ceiling, including zero. *)
let LH_PROGRAM_CEILING = prove
 (`!cap top. cap <= top ==>
    (!e m r z. lh_derives e m r cap z ==> lh_derives e m r top z) /\
    (!catalog e l. lh_program catalog cap e l ==> lh_program catalog top e l) /\
    (!catalog e l. lh_wr_history catalog cap e l ==> lh_wr_history catalog top e l) /\
    (!catalog e ds. lh_wr_validations catalog cap e ds ==> lh_wr_validations catalog top e ds) /\
    (!catalog r e ds l. lh_archive catalog r cap e ds l ==> lh_archive catalog r top e ds l) /\
    (!catalog r e ds out. lh_history catalog r cap e ds out ==> lh_history catalog r top e ds out)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_WR_LIFT]; ASM_MESON_TAC[LH_RAISE_PROGRAM];
    ASM_MESON_TAC[LH_RAISE_WR_HISTORY]; ASM_MESON_TAC[LH_RAISE_WR_VALIDATIONS];
    ASM_MESON_TAC[LH_RAISE_ARCHIVE];
    REWRITE_TAC[LH_ARCHIVE_EXACT] THEN ASM_MESON_TAC[LH_RAISE_ARCHIVE]]);;
