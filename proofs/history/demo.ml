let LH_DEMO_RECORDS = new_definition
 `lh_demo_records =
    [lh_post 0 (lh_sort_tm lh_zero);
     (lh_ordinary 1 0 (lh_sort_tm lh_zero) (lh_open_def (lh_const_tm 0 [])),
         [lh_sig 1 0 (lh_sort_tm lh_zero);lh_delta 1 0 (lh_const_tm 0 [])],[[lh_checked 1 []]]);
     (lh_ordinary 2 0 (lh_sort_tm lh_zero) (lh_opaque_def (lh_const_tm 1 [])),
         [lh_sig 2 0 (lh_sort_tm lh_zero)],[[lh_checked 2 []]]);
     (lh_ordinary 3 0 lh_identity_ty (lh_theorem lh_identity_tm),
         [lh_sig 3 0 lh_identity_ty],[[lh_checked 3 []]])]`;;

let LH_DEMO_EXTRACT = prove
 (`!catalog r. lh_archive catalog r 1 [] lh_demo_history lh_demo_records /\
    lh_program catalog 1 [] lh_demo_records /\ lh_record_run [] lh_demo_records = lh_demo_env /\
    ALL lh_plain_record lh_demo_records`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`catalog:lh_item list->lh_role->num->lh_term->bool`;
    `r:num->num`] LH_DEMO_ADMITTED) THEN
  REWRITE_TAC[LH_ADMITTED; LH_ARCHIVE_EXACT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `l = lh_demo_records` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `lh_archive catalog r 1 [] lh_demo_history l` THEN
    REWRITE_TAC[LH_DEMO_HISTORY; LH_ARCHIVE; LET_DEF; LET_END_DEF; FST; SND; ALL;
      LH_TRANSACTION; APPEND_LCANCEL; LH_PUBLIC_BODY] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[LH_DEMO_RECORDS; LH_POST; MAP; LH_GRANTS; LH_GRANT;
      ITLIST; APPEND; LH_FORMALS; list_of_seq];
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[LH_ARCHIVE_CHECK]; ALL_TAC] THEN
    REWRITE_TAC[LH_DEMO_RECORDS; LH_POST; ALL; LH_PLAIN; FST] THEN MESON_TAC[]]);;

let LH_DEMO_FOLD = prove
 (`!k:num->A->bool raw handler. oc_sizes k ==>
    let w = lh_build k raw handler [] (lh_initial k) lh_demo_records in
     (lh_ax k raw handler [] (lh_initial k) lh_demo_records <=>
         raw (lh_global 0 []) IN lh_class k 0) /\
     w (lh_global 0 []) [] = raw (lh_global 0 []) /\
     w (lh_global 1 []) [] = raw (lh_global 0 []) /\
     w (lh_global 2 []) [] = raw (lh_global 0 []) /\
     w (lh_global 3 []) [] = lh_star k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_DEMO_RECORDS; LH_AX; LH_POST_AX; LH_BUILD] THEN
  REWRITE_TAC[LH_ADVANCE; LH_POST; LH_DECIDE; LH_CONTRIBUTION; FST; SND; LH_CONCAT_MAP;
     ITLIST; I_THM; APPEND; LH_RAW_TEST; injectivity "lh_tx"; distinctness "lh_body"] THEN
  REWRITE_TAC[LH_UPDATE; LH_AT_BODY; LH_EVAL; MAP; LH_LEVAL; MEM; injectivity "lh_item";
     distinctness "lh_item"; ARITH] THEN
  ASM_SIMP_TAC[LH_IDENTITY_STAR; LH_EL_POINTS]);;
