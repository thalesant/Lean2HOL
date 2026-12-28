let lh_wr_checks ths =
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_WR_LIMITS) THEN
  REWRITE_TAC[LH_FORM; LH_TYPE_EQ; LH_HAS; LH_ARGUMENTS; LH_PREFIX; LH_DECL] THEN
  lh_wr_mono (map (REWRITE_RULE[RIGHT_IMP_FORALL_THM])
    (LH_WR_LIFT::LH_WR_SPINE::ths));;

let LH_WR_ALIGN = prove
 (`!cap top. cap <= top ==>
    !es e m r g ds.
    lh_align r cap (lh_derives e m r cap) g es ds
    ==> lh_align r top (lh_derives e m r top) g es ds`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_ALIGN; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks []);;

let LH_WR_FIELD_SIZE = prove
 (`!cap top. cap <= top ==>
    !es e m r h g.
    lh_field_size (lh_derives e m r cap) r cap h g es
    ==> lh_field_size (lh_derives e m r top) r top h g es`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_FIELD_SIZE; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks []);;

let LH_WR_COMPACT_ARGS = prove
 (`!cap top. cap <= top ==>
    !es e env m r g k w xs ys js.
    lh_compact_args (lh_derives e m r cap) (lh_derives env m r cap) g k w xs ys es js
    ==> lh_compact_args (lh_derives e m r top) (lh_derives env m r top) g k w xs ys es js`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_COMPACT_ARGS; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks []);;

let LH_WR_EXPOSE = prove
 (`!cap top. cap <= top ==>
    !bs e env m r fs ps h g k w a sh.
    lh_expose e m r cap (lh_derives e m r cap) (lh_derives env m r cap) fs ps h g k w a bs sh
    ==> lh_expose e m r top (lh_derives e m r top) (lh_derives env m r top) fs ps h g k w a bs sh`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_EXPOSE; LH_COMPACT_DOMAIN; LH_PATH; LH_ENDPOINT; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_COMPACT_ARGS]);;

let LH_WR_POS_FIELDS = prove
 (`!cap top. cap <= top ==>
    !zs e env m r fs ps h g k w i js ss.
    lh_pos_fields e m r cap (lh_derives e m r cap) (lh_derives env m r cap) fs ps h g k w i js zs ss
    ==> lh_pos_fields e m r top (lh_derives e m r top) (lh_derives env m r top) fs ps h g k w i js zs ss`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_POS_FIELDS; LH_COMPACT_DOMAIN; LH_ENDPOINT; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_COMPACT_ARGS; LH_WR_EXPOSE]);;

let LH_WR_POSITIVE = prove
 (`!cap top. cap <= top ==>
    !e exp m r fs ps h vs.
    lh_positive e exp m r cap fs ps h vs
    ==> lh_positive e exp m r top fs ps h vs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_POSITIVE; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_POS_FIELDS]);;

let LH_WR_CTOR_OK = prove
 (`!cap top. cap <= top ==>
    !c e m r fs ps h f.
    lh_ctor_ok e m r cap fs ps h f c
    ==> lh_ctor_ok e m r top fs ps h f c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_CTOR_INDUCT THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_CTOR_OK; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_ALIGN; LH_WR_FIELD_SIZE]);;

let LH_WR_HEADER_OK = prove
 (`!cap top. cap <= top ==>
    !e m r ps h f.
    lh_header_ok e m r cap ps h f
    ==> lh_header_ok e m r top ps h f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_HEADER_OK; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_ALIGN]);;

let LH_WR_CHECK_FAMILIES = prove
 (`!cap top. cap <= top ==>
    !e m r fs ps h.
    lh_check_families e m r cap fs ps h
    ==> lh_check_families e m r top fs ps h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_CHECK_FAMILIES; LH_HEADER_OK; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_CTOR_OK; LH_WR_HEADER_OK]);;

let LH_WR_COPY_GUARDS = prove
 (`!cap top. cap <= top ==>
    !k e sigs m r ps h.
    lh_copy_guards e sigs m r cap ps h k
    ==> lh_copy_guards e sigs m r top ps h k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_KEY5_INDUCT THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_COPY_GUARDS; LH_K52; LH_N2; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks []);;

let LH_WR_EXPANSION = prove
 (`!cap top. cap <= top ==>
    !e m r fs ps h keys hits wide vs.
    lh_expansion e m r cap fs ps h keys hits wide vs
    ==> lh_expansion e m r top fs ps h keys hits wide vs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_EXPANSION; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_COPY_GUARDS]);;

let LH_WR_ORDINARY_OK = prove
 (`!cap top. cap <= top ==>
    !b e r c n a.
    lh_ordinary_ok e r cap c n a b
    ==> lh_ordinary_ok e r top c n a b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_BODY_INDUCT THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_ORDINARY_OK; LH_BODY_OK; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks []);;

let LH_WR_STORED_SIG = prove
 (`!cap top. cap <= top ==>
    !ps vs v r e m i pair.
    lh_stored_sig ps vs v r cap (lh_derives e m r cap) i pair
    ==> lh_stored_sig ps vs v r top (lh_derives e m r top) i pair`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_STORED_SIG; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_ALIGN]);;

let LH_WR_CHILD_CONTEXTS = prove
 (`!cap top. cap <= top ==>
    !r e m g vs peers k.
    lh_child_contexts r cap (lh_derives e m r cap) g vs peers k
    ==> lh_child_contexts r top (lh_derives e m r top) g vs peers k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_CHILD_CONTEXTS; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_ALIGN]);;

let LH_WR_COMPARE_ORIGINAL_ROW = prove
 (`!cap top. cap <= top ==>
    !e n r ps vs v peers k row.
    lh_compare_original_row e n r cap ps vs v peers k row
    ==> lh_compare_original_row e n r top ps vs v peers k row`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_COMPARE_ORIGINAL_ROW; LET_DEF; LET_END_DEF] THEN
  lh_wr_checks [LH_WR_CHILD_CONTEXTS]);;
