let LH_QUOTIENT_DOMAINS = prove
 (`!k:num->A->bool w l limit m r cap.
    let e = lh_record_run [] l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ctor_data k w e /\
    lh_quotient_entries k w e ==> lh_q_domains k w e m r cap`,
  let supplied op us xs out =
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
       `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`m:num`;`r:num->num`;
       `cap:num`;`d:num->A`;op;us;xs;out]
       (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_QUOTIENT_SUPPLIED)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(REWRITE_TAC[LH_QUOTIENT_ROLES;MEM] THEN NO_TAC) THEN ASM_MESON_TAC[];
      REWRITE_TAC[MAP;LENGTH;GSYM (num_CONV `1`);
         ARITH_RULE `SUC 1 = 2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (ASSUME_TAC o REWRITE_RULE[LH_QUOTIENT_OPERATION;distinctness "lh_role";LH_FROM_LIST;
           LENGTH;num_CONV `1`;LT;LT_0;LT_SUC;EL;HD;TL]) STRIP_ASSUME_TAC)] in
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_Q_DOMAINS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_QUOTIENT_MAJORS) THEN
  supplied `lh_r_mk` `[u:lh_level]` `[a:lh_term;rel;x]` `q:lh_term` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`lh_record_run [] l`;
    `r:num->num`;`d:num->A`;`u:lh_level`;`a:lh_term`;`rel:lh_term`;`x:lh_term`;
    `q:lh_term`;`t:lh_term`] (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_Q_MK_DOMAIN)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`b:lh_term`;`h:lh_term`;`z:lh_term`;`res:lh_term`] THEN STRIP_TAC THEN
    supplied `lh_r_qind` `[u:lh_level]` `[a:lh_term;rel;b;h;z]` `res:lh_term` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_Q_IND_DOMAIN) THEN
    MAP_EVERY EXISTS_TAC [`lh_record_run [] l`;`z:lh_term`;`res:lh_term`;`t':lh_term`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`v:lh_level`;`b:lh_term`;`g:lh_term`;`h:lh_term`;`z:lh_term`;`res:lh_term`] THEN
    STRIP_TAC THEN
    supplied `lh_r_qlift` `[u:lh_level;v]` `[a:lh_term;rel;b;g;h;z]` `res:lh_term` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_Q_LIFT_DOMAIN) THEN
    MAP_EVERY EXISTS_TAC [`lh_record_run [] l`;`u:lh_level`;`z:lh_term`;`res:lh_term`;`t':lh_term`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let LH_QUOTIENT_ENTRIES_AGREE = prove
 (`!k:num->A->bool w e v.
    lh_quotient_entries k w e /\ lh_agrees (lh_vocab e) w v ==>
    lh_quotient_entries k v e`,
  REWRITE_TAC[LH_QUOTIENT_ENTRIES;LH_AGREES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_global c ns IN lh_vocab e` ASSUME_TAC THENL
   [REWRITE_TAC[LH_VOCAB;IN_ELIM_THM] THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

let LH_QUOTIENT_CALLERS = prove
 (`!k:num->A->bool w l limit.
    let e = lh_record_run [] l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ctor_data k w e /\
    lh_quotient_entries k w e
    ==> !v m r cap. lh_agrees (lh_vocab e) w v ==> lh_q_domains k v e m r cap`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_QUOTIENT_DOMAINS) THEN
  EXISTS_TAC `limit:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_NO_NEW_BLOCKS THEN
    MAP_EVERY EXISTS_TAC [`lh_record_run [] l`;`w:lh_symbol->A list->A`] THEN
    ASM_REWRITE_TAC[LH_SAME_KEYS;SUBSET_REFL] THEN
    MATCH_MP_TAC LH_ALL_KEYS THEN MAP_EVERY EXISTS_TAC [`lh_catalog`;`limit:num`] THEN
    ASM_REWRITE_TAC[LH_INDEXED; MEM; LH_PREPARED; LH_REGISTER; LH_LISTED; LH_BOUND_NAMES;
       LH_ENV_SUPPORT; LH_EXPORT];
    ASM_MESON_TAC[LH_QUOTIENT_ENTRIES_AGREE]]);;
