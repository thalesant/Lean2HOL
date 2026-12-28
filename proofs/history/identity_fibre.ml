let LH_IDENTITY_FIBRE = prove
 (`!k:num->A->bool y e c d i a x z.
    let f = lh_identity_family c d in
    let eqv = lh_run_args k (y (lh_global c [i]) []) [a;x;z] in
    lh_ctor_data k y e /\ lh_listed e f /\ MEM (lh_checked d [i]) e /\
    a IN lh_class k i /\ x IN lh_el k a /\ z IN lh_el k a
    ==> eqv = lh_prp k (x = z)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;
     `lh_identity_family c d`;`0`;`i:num`] LH_ISSUED_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[LH_IDENTITY_FAMILY;LET_DEF;LET_END_DEF;LH_NAME;LH_PARS;LH_INDICES;
    LH_CTORS; LH_HEIGHT; LENGTH; LT; EL; HD; LH_CNAME;LH_LEVAL] THEN
  DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  DISCH_THEN(MP_TAC o SPECL [`[a:A;x]`;`lh_push (x:A) (lh_push a (\p:num. lh_star (k:num->A->bool)))`;
    `[z:A]`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LH_WALK_FIELDS;LH_INDEX_SPINE] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`lh_sort_tm (lh_param 0)`;`a:A`;`[x:A]`] THEN
      ASM_SIMP_TAC[LH_EVAL; LH_EL_POINTS; LH_LEVAL] THEN
      MAP_EVERY EXISTS_TAC [`lh_var 0`;`x:A`;`[]:A list`];
      MAP_EVERY EXISTS_TAC [`lh_var 1`;`z:A`;`[]:A list`]] THEN
    ASM_REWRITE_TAC[LH_EVAL; LH_PUSH; num_CONV `1`]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_RESTORED_CASES o CONJ (ASSUME `oc_sizes (k:num->A->bool)`)) THEN
  REWRITE_TAC[LH_CTOR_MEANINGS; LH_CTORS; MAP; LH_RUN_ARGS; APPEND; LENGTH; LT;
    LH_CTOR_MEANING; LH_FIELDS; LH_RESULTS; LH_EVAL; LH_PUSH; LH_WALK_FIELDS; LH_MAKE] THEN
  STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
    `lh_prp (k:num->A->bool) (lh_star k IN lh_el k
      (lh_app k (lh_app k (lh_app k (y (lh_global c [i]) ([]:A list)) a) x) z))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC LH_PROP_CODE THEN ASM_REWRITE_TAC[]; AP_TERM_TAC] THEN
  ASM_REWRITE_TAC[UNWIND_THM1; UNWIND_THM2; EL; HD; SND; LH_WALK_FIELDS; LH_MAKE; CONS_11; LH_PUSH; GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM]);;

let LH_HISTORY_IDENTITY = prove
 (`!k:num->A->bool y l limit i.
    let e = lh_record_run [] l in
    let eqv = y (lh_global (lh_id_of e lh_r_identity) [i]) [] in
    lh_program lh_catalog limit [] l /\ lh_ctor_data k y e /\
    lh_present e [lh_r_identity;lh_r_refl] /\
    MEM (lh_checked (lh_id_of e lh_r_identity) [i]) e
    ==> !a x z. a IN lh_class k i /\ x IN lh_el k a /\ z IN lh_el k a
        ==> lh_app k (lh_app k (lh_app k eqv a) x) z = lh_prp k (x = z)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> CHOOSE_TAC(MATCH_MP
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_IDENTITY_REGISTRATION) (CONJ p q)))) THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`i:num`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_IDENTITY_GRANTS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF;LH_RUN_ARGS] LH_IDENTITY_FIBRE) THEN
  MAP_EVERY EXISTS_TAC [`lh_record_run [] l`;`lh_id_of (lh_record_run [] l) lh_r_refl`] THEN
  ASM_REWRITE_TAC[LH_LISTED] THEN ASM_MESON_TAC[MEM]);;
