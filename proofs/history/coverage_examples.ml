let LH_WR_MISSING_KEY = prove
 (`!m r. ~lh_wr_status (lh_record_run [] [lh_unused_level_record]) m r []
                    (lh_const_tm 4 [lh_succ lh_zero])`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_WR_STATUS_BOUND) THEN
  REWRITE_TAC[LH_PROOF_FIELD] THEN
  MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TEMPLATE_GAP) THEN MESON_TAC[LE_REFL]);;

let LH_WR_LEVEL_RECORD = new_definition
 `lh_wr_level_record =
    (lh_ordinary 4 1 (lh_sort_tm (lh_param 0)) lh_postulate,
     [lh_sig 4 1 (lh_sort_tm (lh_param 0))],[\i:num. 0])`;;

let LH_WR_FOREIGN = prove
 (`!catalog r. r 0 = 1 ==>
     lh_wr_history catalog 1 [] [lh_wr_level_record] /\
     MAP lh_wr_record [lh_wr_level_record] = [lh_level_record] /\
     (!ds. ~lh_archive catalog r 1 [] ds (MAP lh_wr_record [lh_wr_level_record])) /\
     lh_derives (lh_wr_run [] [lh_wr_level_record]) 1 r 1
        (lh_eq [] (lh_const_tm 4 [lh_zero]) (lh_const_tm 4 [lh_zero]) (lh_sort_tm lh_zero))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `MAP lh_wr_record [lh_wr_level_record] = [lh_level_record]` ASSUME_TAC THENL
   [REWRITE_TAC[LH_WR_RECORD; LH_WR_LEVEL_RECORD; LH_LEVEL_RECORD; MAP; LH_EXEC_TX;
      FST; SND; LH_GRANTS; ITLIST; LH_GRANT; LH_FORMAL_KEY; num_CONV `1`;
      list_of_seq; APPEND]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM LH_WR_PREFIX] THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_WR_HISTORY; LH_WR_STEP; LH_WR_LEVEL_RECORD; LH_WR_TRANSACTION;
        LH_ORDINARY_OK; LH_FRESH_ONE; MEM; LH_BODY_OK; LH_PUBLIC_BODY;
        FST; SND; ALL; NOT_CONS_NIL; LH_FORM; LH_TYPE_EQ] THEN
    EXISTS_TAC `lh_succ (lh_param 0)` THEN
    CONJ_TAC THENL [REWRITE_TAC[LH_LEVAL] THEN ARITH_TAC;
     MATCH_MP_TAC LH_SORT_INTRO THEN
     REWRITE_TAC[LH_LSCOPE; LH_LVARS; IN_SING; LH_LEVAL] THEN ARITH_TAC];
    ASM_MESON_TAC[LH_FOREIGN_SCHEDULE; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_FOREIGN_CALL]]);;

let LH_WR_DOMAINS_CONS = prove
 (`!a zs r cap p g. lh_form r cap p g a /\ lh_wr_domains r cap p (lh_ext g a) zs
     ==> lh_wr_domains r cap p g (CONS (lh_assume a) zs)`,
  REWRITE_TAC[LH_WR_DOMAINS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `xs:lh_entry list` list_CASES) THEN
  REWRITE_TAC[APPEND; CONS_11; APPEND_NIL] THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:lh_entry list`; `z:lh_entry`; `ys:lh_entry list`]) THEN
  ASM_REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND]);;

let LH_WR_FROM_ALIGN = prove
 (`!es r cap p g. lh_align r cap p g es es ==> lh_wr_domains r cap p g es`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_WR_DOMAINS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL];
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [LH_ALIGN] THEN
    REWRITE_TAC[CONS_11] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_WR_DOMAINS_CONS THEN
    ASM_MESON_TAC[LH_ENTRY_INJ; LH_FORM]]);;

let LH_WR_PAIRS_SELF = prove
 (`!es r cap p g. lh_wr_domains r cap p g es ==> lh_wr_pairs r cap p g es es`,
  REWRITE_TAC[LH_WR_DOMAINS; LH_WR_PAIRS; LH_FORM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `z:lh_entry = w` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `EL (LENGTH (xs:lh_entry list)):lh_entry list->lh_entry`
      (TRANS (SYM (ASSUME `es = APPEND xs (CONS (z:lh_entry) ys)`))
                  (ASSUME `es = APPEND us (CONS (w:lh_entry) vs)`))) THEN
    ASM_REWRITE_TAC[EL_APPEND; LT_REFL; SUB_REFL; EL; HD];
    ASM_MESON_TAC[]]);;

let LH_WR_SELF_SIG = prove
 (`!ps vs v r cap p i. let pair = lh_peer_tel ps vs v i,lh_peer_result vs i in
    lh_stored_sig ps vs v r cap p i pair ==> lh_wr_sig ps vs v r cap p i pair`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_STORED_SIG; LH_WR_SIG; FST; SND] THEN
  MESON_TAC[LH_WR_FROM_ALIGN; LH_WR_PAIRS_SELF]);;

let LH_WR_TWO_PACK = prove
 (`!r. lh_submitted_pack
     (APPEND lh_two_public (lh_grants r (APPEND (lh_headers 0 [lh_two_family])
                                                 (lh_con_sigs 0 [lh_two_family]))))
     (lh_permit r (lh_headers 0 [lh_two_family])) 0 r 3 [] (lh_succ lh_zero)
     [lh_two_family] lh_two_views lh_two_pack`,
  GEN_TAC THEN MP_TAC(SPEC `r:num->num` LH_TWO_PACK_OK) THEN
  REWRITE_TAC[LH_TWO_PACK; LH_PACK_OK; LH_WR_PACK; LH_WR_ELIM; LH_ELIM; LH_LARGE_ELIM;
    LH_LEVAL; ARITH_RULE `0 < SUC n`] THEN
  REWRITE_TAC[REWRITE_CONV lh_two_generated `lh_enum lh_two_views`;
    REWRITE_CONV lh_two_generated `lh_enum (lh_rows lh_two_views)`; ALL2] THEN
  REPEAT STRIP_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WR_SELF_SIG))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_ROW_CHECK]) THEN
  REWRITE_TAC[LH_WR_ROW; LET_DEF; LET_END_DEF; LH_HAS; PAIR_EQ;
    REWRITE_CONV lh_two_generated `FST (EL 0 (lh_rows lh_two_views))`;
    REWRITE_CONV lh_two_generated `lh_cname (lh_row_ctor lh_two_views 0)`;
    REWRITE_CONV lh_two_generated `lh_row_shapes lh_two_views 0`;
    REWRITE_CONV lh_two_generated `lh_children [lh_plain;lh_plain]`; MEM;
    REWRITE_CONV lh_two_generated `lh_formals 0`] THEN
  STRIP_TAC THEN EXISTS_TAC `lh_row_body [] lh_two_views [2] 0` THEN
  ASM_REWRITE_TAC[num_CONV `1`]);;

let LH_WR_TWO_STEP = prove
 (`!r. lh_wr_step lh_catalog 3 [] (lh_two_tx,lh_two_out,[r])`,
  GEN_TAC THEN MP_TAC(SPEC `r:num->num` LH_TWO_INSTALL) THEN
  REWRITE_TAC[LH_WR_STEP; LH_TWO_TX; LH_WR_TRANSACTION; LH_WR_INSTALL; LH_INSTALL;
    LET_DEF; LET_END_DEF; SND; FST; ALL; NOT_CONS_NIL; APPEND; HD;
    REWRITE_CONV [LH_TWO_FAMILY; LH_PARS] `lh_pars lh_two_family`;
    REWRITE_CONV [LH_TWO_FAMILY; LH_HEIGHT] `lh_height lh_two_family`;
    GSYM LH_TWO_PUBLIC; LH_WR_TWO_PACK] THEN SIMP_TAC[]);;

let LH_WR_TWO_HISTORY = prove
 (`!k:num->A->bool raw r.
    let l = [(lh_two_tx,lh_two_out,[r])] in
    oc_sizes k ==> lh_wr_history lh_catalog 3 [] l /\
       lh_wr_run [] l = lh_permit r lh_two_out /\
       lh_interpretation k (lh_permit r lh_two_out) (lh_wr_table k raw l)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `l = [(lh_two_tx,lh_two_out,[r:num->num])]` THEN
  SUBGOAL_THEN `lh_wr_history lh_catalog 3 [] l` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN REWRITE_TAC[LH_WR_HISTORY; LH_WR_TWO_STEP]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_wr_run [] l = lh_permit r lh_two_out` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN REWRITE_TAC[LH_WR_RUN; LH_WR_ITEMS; LH_PERMIT; FST; SND;
      LH_CONCAT_MAP; ITLIST; APPEND; APPEND_NIL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `raw:lh_symbol->A`; `3`;
     `l:(lh_tx#lh_item list#(num->num)list)list`] LH_FULL_HISTORY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP LH_WR_POSTULATES th)]) THEN
  EXPAND_TAC "l" THEN REWRITE_TAC[MAP; LH_AX; LH_WR_POST; LH_RAW_TEST; FST;
                                   LH_TWO_TX; distinctness "lh_tx"]);;
