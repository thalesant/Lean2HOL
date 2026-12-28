let LH_RAISE_SINGLETON_FIELDS = prove
 (`!cap top. cap <= top ==>
    !zs e m r g js.
    lh_singleton_fields e m r cap g js zs
    ==> lh_singleton_fields e m r top g js zs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_SINGLETON_FIELDS; LH_PROOF_FIELD; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks []);;

let LH_RAISE_ELIM = prove
 (`!cap top. cap <= top ==>
    !exp m r wide h v.
    lh_elim exp m r cap wide h v
    ==> lh_elim exp m r top wide h v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_ELIM; LH_LARGE_ELIM; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_RAISE_SINGLETON_FIELDS]);;

let LH_RAISE_WR_ELIM = prove
 (`!cap top. cap <= top ==>
    !exp m r wide h v.
    lh_wr_elim exp m r cap wide h v
    ==> lh_wr_elim exp m r top wide h v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_WR_ELIM; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks []);;

let LH_RAISE_WR_SIG = prove
 (`!cap top. cap <= top ==>
    !ps vs v r e m i pair.
    lh_wr_sig ps vs v r cap (lh_derives e m r cap) i pair
    ==> lh_wr_sig ps vs v r top (lh_derives e m r top) i pair`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_WR_SIG; LH_WR_DOMAINS; LH_WR_PAIRS; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks []);;

let LH_RAISE_WR_ROW = prove
 (`!cap top. cap <= top ==>
    !e n r ps vs v peers k row.
    lh_wr_row e n r cap ps vs v peers k row
    ==> lh_wr_row e n r top ps vs v peers k row`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_WR_ROW; LH_WR_DOMAINS; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks []);;

let LH_RAISE_ANSWER_MATCH = prove
 (`!cap top. cap <= top ==>
    !r e m g us vs peers ss j x.
    lh_answer_match r cap (lh_derives e m r cap) g us vs peers ss j x
    ==> lh_answer_match r top (lh_derives e m r top) g us vs peers ss j x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_ANSWER_MATCH; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_ALIGN]);;

let LH_RAISE_ROW_CHECK = prove
 (`!cap top. cap <= top ==>
    !e n r ps vs v peers k row.
    lh_row_check e n r cap ps vs v peers k row
    ==> lh_row_check e n r top ps vs v peers k row`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_ROW_CHECK; LH_ROW_MATCH; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_RAISE_ANSWER_MATCH]);;

let LH_RAISE_PACK_OK = prove
 (`!cap top. cap <= top ==>
    !a e exp m r ps h wide vs.
    lh_pack_ok e exp m r cap ps h wide vs a
    ==> lh_pack_ok e exp m r top ps h wide vs a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_PACK_INDUCT THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_PACK_OK; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_RAISE_ELIM; LH_WR_STORED_SIG; LH_RAISE_ROW_CHECK]);;

let LH_RAISE_SUBMITTED_PACK = prove
 (`!cap top. cap <= top ==>
    !a e exp m r ps h wide vs.
    lh_submitted_pack e exp m r cap ps h wide vs a
    ==> lh_submitted_pack e exp m r top ps h wide vs a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_PACK_INDUCT THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_WR_PACK; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_RAISE_WR_ELIM; LH_RAISE_WR_SIG; LH_RAISE_WR_ROW]);;

let LH_RAISE_INSTALL = prove
 (`!cap top. cap <= top ==>
    !e m r fs keys hits wide vs packs out.
    lh_install e m r cap fs keys hits wide vs packs out
    ==> lh_install e m r top fs keys hits wide vs packs out`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_INSTALL; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_CHECK_FAMILIES; LH_WR_EXPANSION; LH_WR_POSITIVE; LH_RAISE_PACK_OK]);;

let LH_RAISE_SUBMITTED_INSTALL = prove
 (`!cap top. cap <= top ==>
    !e m r fs keys hits wide vs packs out.
    lh_submitted_install e m r cap fs keys hits wide vs packs out
    ==> lh_submitted_install e m r top fs keys hits wide vs packs out`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_WR_INSTALL; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_CHECK_FAMILIES; LH_WR_EXPANSION; LH_WR_POSITIVE; LH_RAISE_SUBMITTED_PACK]);;

let LH_RAISE_TRANSACTION = prove
 (`!cap top. cap <= top ==>
    !tx catalog e r out.
    lh_transaction catalog e r cap tx out
    ==> lh_transaction catalog e r top tx out`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_TX_INDUCT THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_TRANSACTION; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_ORDINARY_OK; LH_RAISE_INSTALL]);;

let LH_RAISE_SUBMITTED_TX = prove
 (`!cap top. cap <= top ==>
    !tx catalog e r out.
    lh_submitted_tx catalog e r cap tx out
    ==> lh_submitted_tx catalog e r top tx out`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_TX_INDUCT THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_WR_TRANSACTION; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_ORDINARY_OK; LH_RAISE_SUBMITTED_INSTALL]);;
