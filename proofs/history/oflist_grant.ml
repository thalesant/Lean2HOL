let LH_SINGLE_VOCAB = prove
 (`!e c i. ~MEM lh_templates e /\ lh_global c [i] IN lh_vocab e
    ==> MEM (lh_checked c [i]) e \/
        (i = 0 /\ lh_present e lh_text_roles /\
         ?op. MEM op [lh_r_list;lh_r_nil;lh_r_cons] /\ MEM (lh_roleof op c) e)`,
  REWRITE_TAC[LH_VOCAB;IN_ELIM_THM;injectivity "lh_symbol";distinctness "lh_symbol";
    CONS_11;NOT_CONS_NIL;LH_TEXT_ROLES] THEN MESON_TAC[]);;

let LH_OFLIST_READ = prove
 (`!e n t s. lh_prepared e /\ lh_prim_scheme e lh_r_oflist n t /\
    (!i. ~MEM (lh_roleof lh_r_oflist i) e) /\ lh_reads (lh_vocab e) s t
    ==> lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
        MEM (lh_checked (lh_id_of e lh_r_list) [0]) e`,
  REWRITE_TAC[LH_PRIM_SCHEME; LH_QUOT_SCHEME; LH_OPS; MEM; distinctness "lh_role"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_PRESENT; ALL]; ALL_TAC] THEN
  UNDISCH_TAC `lh_reads (lh_vocab e) s t` THEN
  ASM_REWRITE_TAC[LH_ARR_TM;LH_CALL;LH_APPS;LH_READS;MAP;LH_LEVAL] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `~lh_present e lh_text_roles` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LH_PRESENT;LH_TEXT_ROLES;ALL]; ASM_MESON_TAC[LH_SINGLE_VOCAB; LH_PREPARED; LH_REGISTER]]);;

let LH_OFLIST_KEY = prove
 (`!xs limit a c n t b.
    let e = lh_record_run [] xs in
    lh_program lh_catalog limit [] xs /\ lh_prepared e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_builtin lh_r_oflist c n t b
    ==> lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
        MEM (lh_checked (lh_id_of e lh_r_list) [0]) e`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  MATCH_MP_TAC LH_OFLIST_READ THEN MAP_EVERY EXISTS_TAC [`n:num`;`t:lh_term`;`s:num->num`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_READS) THEN ASM_MESON_TAC[]);;

let LH_OFLIST_GRANT = prove
 (`!l limit c. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM (lh_roleof lh_r_oflist c) e
    ==> lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
        MEM (lh_checked (lh_id_of e lh_r_list) [0]) e`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`lh_r_oflist`;`c:num`]
    LH_BUILTIN_ORIGIN) THEN
  ASM_REWRITE_TAC[LH_BASE_ROLE;LH_NAT_ROLES;LH_BOOL_ROLES;APPEND;MEM;distinctness "lh_role"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PROGRAM_APPEND]) THEN
  MP_TAC(SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
    `a:lh_tx#lh_item list#(lh_item list)list`;`c:num`;`n:num`;`t:lh_term`;`b:lh_body`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_OFLIST_KEY)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_STABLE_ROLES] o MATCH_MP LH_PREFIX_ROLES) THEN
  ASM_SIMP_TAC[MEM] THEN
  MP_TAC(REWRITE_RULE[LH_INCLUDES] (SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `CONS (a:lh_tx#lh_item list#(lh_item list)list) ys`] LH_PREFIX_INCLUDES)) THEN
  ASM_MESON_TAC[MEM]);;
