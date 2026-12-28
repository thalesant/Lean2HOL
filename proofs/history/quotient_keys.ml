let LH_QUOTIENT_READS = prove
 (`!e op n t s.
    lh_quot_scheme e op n t /\ lh_reads (lh_vocab e) s t
    ==> (op = lh_r_quot /\ n = 1) \/
        (op = lh_r_mk /\ n = 1 /\ lh_global (lh_id_of e lh_r_quot) [s 0] IN lh_vocab e) \/
        (op = lh_r_qlift /\ n = 2 /\ lh_global (lh_id_of e lh_r_quot) [s 0] IN lh_vocab e /\
            lh_global (lh_id_of e lh_r_identity) [s 1] IN lh_vocab e) \/
        (op = lh_r_qind /\ n = 1 /\ lh_global (lh_id_of e lh_r_quot) [s 0] IN lh_vocab e /\
            lh_global (lh_id_of e lh_r_mk) [s 0] IN lh_vocab e)`,
  REWRITE_TAC[LH_QUOT_SCHEME] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[LH_CLOSE; LH_BIND; LH_QPARAMS; APPEND; ITLIST; LH_ARR_TM;
    LH_RESPECT; LH_QAT; LH_WEAKEN; LH_CALL; LH_APPS; LH_RENAME;
    LH_READS; MAP; LH_LEVAL; distinctness "lh_role"] THEN MESON_TAC[]);;

let LH_QUOTIENT_KEYS = prove
 (`!l limit op n t s. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_quot_scheme e op n t /\ lh_reads (lh_vocab e) s t
    ==> (~(op = lh_r_quot) ==> MEM (lh_checked (lh_id_of e lh_r_quot) [s 0]) e) /\
        (op = lh_r_qind ==> MEM (lh_checked (lh_id_of e lh_r_mk) [s 0]) e) /\
        (op = lh_r_qlift ==>
            MEM (lh_checked (lh_id_of e lh_r_identity) [s 1]) e /\
            MEM (lh_checked (lh_id_of e lh_r_refl) [s 1]) e)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> STRIP_ASSUME_TAC(MATCH_MP LH_QUOTIENT_READS (CONJ p q)))) THEN
  ASM_REWRITE_TAC[distinctness "lh_role"] THEN
  REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_VOCAB_GRANTED) THEN
    EXISTS_TAC `limit:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`(s:num->num) 1`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_IDENTITY_GRANTS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_QUOT_SCHEME]) THEN
      ASM_REWRITE_TAC[LH_PRESENT; ALL;distinctness "lh_role"] THEN MESON_TAC[];
      ASM_MESON_TAC[REWRITE_RULE[LET_DEF;LET_END_DEF] LH_VOCAB_GRANTED]];
    SIMP_TAC[]]);;
