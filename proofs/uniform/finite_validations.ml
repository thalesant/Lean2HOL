let LH_ISSUE_SUPPORT = prove
 (`!items. ?b. !r s. lh_agree_below b r s ==> lh_grants r items = lh_grants s items`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_GRANTS; ITLIST] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `b:num`) THEN
  SUBGOAL_THEN `?k. !r s. lh_agree_below k r s ==> lh_grant r h = lh_grant s h`
    (X_CHOOSE_TAC `k:num`) THENL
   [SPEC_TAC(`h:lh_item`,`h:lh_item`) THEN MATCH_MP_TAC LH_ITEM_INDUCT THEN
    REWRITE_TAC[LH_GRANT; LH_FORMAL_KEY] THEN MESON_TAC[LH_BELOW_SEQ];
    EXISTS_TAC `MAX k b` THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_GRANTS]) THEN BINOP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC LH_BELOW_RESTRICT THEN EXISTS_TAC `MAX k b` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let LH_FINITE_VALIDATION = prove
 (`!tx items r. ?s. lh_fs s /\ lh_grants r items = lh_grants s items /\
     !catalog e cap out. lh_submitted_tx catalog e r cap tx out ==>
                          lh_submitted_tx catalog e s cap tx out`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `tx:lh_tx` LH_VALIDATION_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN
  MP_TAC(SPEC `items:lh_item list` LH_ISSUE_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  MP_TAC(SPECL [`MAX k b`; `r:num->num`] LH_BELOW_FINITE) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s:num->num` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC LH_BELOW_RESTRICT THEN EXISTS_TAC `MAX k b` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let LH_FS_AT = new_definition
 `lh_fs_at tx items r =
    @s. lh_fs s /\ lh_grants r items = lh_grants s items /\
        !catalog e cap out. lh_submitted_tx catalog e r cap tx out ==>
                             lh_submitted_tx catalog e s cap tx out`;;

let LH_FS_AT_SPEC = prove
 (`!tx items r. lh_fs (lh_fs_at tx items r) /\
     lh_grants r items = lh_grants (lh_fs_at tx items r) items /\
     !catalog e cap out. lh_submitted_tx catalog e r cap tx out ==>
                          lh_submitted_tx catalog e (lh_fs_at tx items r) cap tx out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_FS_AT] THEN CONV_TAC SELECT_CONV THEN
  MATCH_ACCEPT_TAC LH_FINITE_VALIDATION);;

let LH_FS_RECORD = new_definition
 `lh_fs_record (a:lh_tx#lh_item list#(num->num)list) =
   (FST a,FST(SND a),MAP (lh_fs_at (FST a) (FST(SND a))) (SND(SND a)))`;;

let LH_FINITE_RECORD = prove
 (`!a. lh_wr_record (lh_fs_record a) = lh_wr_record a`,
  GEN_TAC THEN REWRITE_TAC[LH_FS_RECORD; LH_WR_RECORD; GSYM MAP_o; o_DEF; PAIR_EQ] THEN
  MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 (SPEC_ALL LH_FS_AT_SPEC))));;

let LH_FS_STEP = prove
 (`!a. ALL lh_fs (SND(SND(lh_fs_record a))) /\
       (!catalog cap e. lh_wr_step catalog cap e a ==>
                        lh_wr_step catalog cap e (lh_fs_record a))`,
  REWRITE_TAC[LH_WR_STEP; LH_FS_RECORD; MAP_EQ_NIL; ALL_MAP; o_DEF] THEN
  GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
    MATCH_ACCEPT_TAC (CONJUNCT1(SPEC_ALL LH_FS_AT_SPEC));
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM ALL_MEM]) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    MESON_TAC[CONJUNCT2(CONJUNCT2(SPEC_ALL LH_FS_AT_SPEC))]]);;

let LH_FINITE_WITNESSES = prove
 (`!l. ALL (\a. ALL lh_fs (SND(SND a))) (MAP lh_fs_record l) /\
       MAP lh_wr_record (MAP lh_fs_record l) = MAP lh_wr_record l /\
       MAP FST (MAP lh_fs_record l) = MAP FST l /\
       !catalog cap e. lh_wr_history catalog cap e l ==>
                       lh_wr_history catalog cap e (MAP lh_fs_record l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; ALL; LH_WR_HISTORY; LH_FINITE_RECORD] THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[LH_FS_STEP; LH_FS_RECORD; LH_WR_HISTORY] THEN
  MP_TAC(SPEC `h:lh_tx#lh_item list#(num->num)list` LH_FS_STEP) THEN
  MP_TAC(SPEC `h:lh_tx#lh_item list#(num->num)list` LH_FINITE_RECORD) THEN
  DISCH_THEN(MP_TAC o AP_TERM `lh_contribution`) THEN
  REWRITE_TAC[LH_WR_OUTPUT; LH_FS_RECORD] THEN ASM_MESON_TAC[]);;
