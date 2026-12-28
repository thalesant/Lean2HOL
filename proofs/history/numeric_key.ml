let LH_REGISTERED_HEADER = prove
 (`!l cap m fs nr f.
    lh_program lh_catalog cap [] l /\ MEM (lh_block m fs nr) (lh_record_run [] l) /\ MEM f fs
    ==> MEM (lh_sig (lh_name f) m (lh_header f)) (lh_record_run [] l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_LOCATE_BLOCK) THEN
  REWRITE_TAC[MEM] THEN DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  SUBGOAL_THEN `?ks hits wide vs packs. FST (a:lh_tx#lh_item list#(lh_item list)list) =
      lh_inductives m fs ks hits wide vs packs` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_RECORD_BLOCK]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (lh_sig (lh_name f) m (lh_header f)) (lh_record_out (lh_record_run [] xs) a)`
    ASSUME_TAC THENL
   [REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN DISJ2_TAC THEN
    ASM_MESON_TAC[LH_ISSUED_HEADER];
    ASM_MESON_TAC[LH_SAME_KEYS; LH_NAMED]]);;

let LH_NUMERIC_HEADER = prove
 (`!l limit c. let public = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_numeric_owner public c
    ==> ?t. MEM (lh_sig c 0 t) public`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[LH_BASE_SHAPE] (MATCH_MP LH_HISTORY_BASE_SHAPE th))) THEN
  MP_TAC(ISPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`0`;
    `[lh_fam c [] [] (lh_succ lh_zero) cs]`;`nr:num list`;`lh_fam c [] [] (lh_succ lh_zero) cs`]
     LH_REGISTERED_HEADER) THEN ASM_REWRITE_TAC[MEM; LH_NAME] THEN MESON_TAC[]);;

let LH_NUMERIC_KEY = prove
 (`!k:num->A->bool v l limit m r cap f j levels t.
    let public = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_numeric_owner public (lh_name f) /\
    lh_keeps_ctor k v public f j /\
    lh_decl public m r cap (lh_cname (EL j (lh_ctors f))) levels t
    ==> levels = []`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`lh_name f`,`c:num`] (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_NUMERIC_HEADER))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `u:lh_term`) THEN
  SUBGOAL_THEN `lh_register (lh_record_run [] l)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_PROGRAM_REGISTER THEN MAP_EVERY EXISTS_TAC [`lh_catalog`;`limit:num`] THEN
    ASM_REWRITE_TAC[LH_REGISTER; LH_LISTED; MEM]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `MAP (lh_leval r) levels` o GEN_REWRITE_RULE I [LH_KEEPS_CTOR]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_DECL; LH_INSTANCE_OK; LH_REGISTER]; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`0`;`u:lh_term`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST_ALL_TAC o SYM o CONJUNCT1)] THEN
  ASM_MESON_TAC[LENGTH_LIST_OF_SEQ; LENGTH_MAP; LENGTH_EQ_NIL]);;

let LH_SUPPLIED_HEADER_KEY = prove
 (`!k:num->A->bool y old f j n r cap levels t.
    lh_register old /\ lh_keeps_ctor k y old f j /\
    lh_decl old n r cap (lh_cname (EL j (lh_ctors f))) levels t
    ==> lh_global (lh_name f) (MAP (lh_leval r) levels) IN lh_vocab old`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `MAP (lh_leval r) levels` o GEN_REWRITE_RULE I [LH_KEEPS_CTOR]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_DECL; LH_INSTANCE_OK; LH_REGISTER]; STRIP_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> rhs(concl th) = `MAP (lh_leval r) levels`)) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF;LET_END_DEF] LH_CTOR_SITE]) THEN
  MESON_TAC[MEM_EXISTS_EL; LH_ROOT_KEY]);;
