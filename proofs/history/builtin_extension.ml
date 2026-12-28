let LH_BUILTIN_ADVANCE = prove
 (`!k:num->A->bool raw handler limit l t op c n a b.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let out = lh_record_out e t and v = lh_advance k raw handler e w t in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ lh_agrees (lh_vocab e) w v /\ lh_has_arithmetic k v out /\
    (!u m r cap. lh_agrees (lh_vocab out) v u ==> lh_q_domains k u out m r cap) /\
    (!s d. lh_backs e t s ==>
      let ns = list_of_seq s n in
      v (lh_global c ns) [] IN lh_el k (lh_eval k v (lh_from_list ns) d a) /\
      (!x. b = lh_open_def x ==> v (lh_global c ns) [] = lh_eval k v (lh_from_list ns) d x))
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_ARITHMETIC_PREFIX]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_REALIZED_HERE)) THEN
  let e = `lh_record_run [] l` and w = `lh_prefix_table (k:num->A->bool) raw handler l` in
  MP_TAC(SPECL [`limit:num`;e;`t:lh_tx#lh_item list#(lh_item list)list`;`op:lh_role`;
    `c:num`;`n:num`;`a:lh_term`;`b:lh_body`] (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_SHAPE)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `lh_prior_uses (k:num->A->bool)
    (lh_advance k raw handler (lh_record_run [] l) (lh_prefix_table k raw handler l) t)
    (lh_record_out (lh_record_run [] l) t)` ASSUME_TAC THENL
   [REWRITE_TAC[LH_PRIOR_USES; LH_PRIMITIVES_READY] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [LH_HAS_ARITHMETIC]) THEN
    REPEAT GEN_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[LH_AGREES_REFL]; FIRST_ASSUM ACCEPT_TAC;
      GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]]] THEN
    MATCH_MP_TAC LH_OLD_GROUP THEN EXISTS_TAC e THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[LH_PREPARED]; ASM_MESON_TAC[LH_PREPARED;LH_REGISTER];
      FIRST_ASSUM(MP_TAC o SPEC `u:lh_symbol->A list->A` o CONJUNCT2 o
       SPECL [`m:num`;`r:num->num`;`cap:num`] o GEN_REWRITE_RULE I [LH_PRIOR_USES]) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[LH_AGREES;SUBSET]; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `lh_ctor_data (k:num->A->bool)
    (lh_advance k raw handler (lh_record_run [] l) (lh_prefix_table k raw handler l) t)
    (lh_record_out (lh_record_run [] l) t)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_NO_NEW_BLOCKS THEN MAP_EVERY EXISTS_TAC [e;w] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_ARITHMETIC_PREFIX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_ADVANCE) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[LH_RAW_TEST; distinctness "lh_tx"]; ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC LH_CTOR_EXTENSION THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
      `lh_export (lh_record_out (lh_record_run [] l) t) j /\ ~lh_export (lh_record_run [] l) j`)
      o SPEC `j:lh_request`) THEN
    ASM_REWRITE_TAC[LH_MEETS] THEN ASM_MESON_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[LH_PREFIX_TABLE]) THEN
    ASM_REWRITE_TAC[LH_PREFIX_TABLE;LH_FOLD_APPEND;LH_PROGRAM_APPEND;LH_RECORD_RUN;LH_BUILD]]);;

let LH_UNCHANGED_QUOTIENT = prove
 (`!k:num->A->bool w e v out op.
    lh_prepared e /\ lh_prepared out /\ lh_same_keys e out /\ lh_vocab e SUBSET lh_vocab out /\
    lh_agrees (lh_vocab e) w v /\ lh_prior_uses k w e /\
    (!p. ~(p = op) ==> !i. MEM (lh_roleof p i) out <=> MEM (lh_roleof p i) e) /\
    ~MEM op [lh_r_quot;lh_r_mk;lh_r_qind;lh_r_qlift]
    ==> !u m r cap. lh_agrees (lh_vocab out) v u ==> lh_q_domains k u out m r cap`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_agrees (lh_vocab e) (w:lh_symbol->A list->A) u` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_AGREES; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC LH_KEEP_QUOT_USE THEN EXISTS_TAC `e:lh_item list` THEN
  SUBGOAL_THEN `~(lh_r_quot = op) /\ ~(lh_r_mk = op) /\ ~(lh_r_qind = op) /\ ~(lh_r_qlift = op)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_bound_names e /\ ~MEM lh_templates out /\ lh_q_domains (k:num->A->bool) u e m r cap`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER; LH_PRIOR_USES]; ALL_TAC] THEN
  ASM_SIMP_TAC[FUN_EQ_THM;LH_QMAJOR;LH_ID_OF; LH_PRESENT; ALL]);;
