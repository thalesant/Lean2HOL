let LH_BLOCK_AT_RANK = prove
 (`!l cap n fs nr c.
    lh_program lh_catalog cap [] l /\ MEM (lh_block n fs nr) (lh_record_run [] l) /\
    MEM c (MAP lh_name fs)
    ==> ?ks hits wide vs packs.
      FST (EL (lh_record_rank l c - 1) l) = lh_inductives n fs ks hits wide vs packs`,
  REWRITE_TAC[MEM_MAP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_LOCATE_BLOCK) THEN
  REWRITE_TAC[MEM] THEN DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  SUBGOAL_THEN `?ks hits wide vs packs. FST (a:lh_tx#lh_item list#(lh_item list)list) = lh_inductives n fs ks hits wide vs packs`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_RECORD_BLOCK]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_record_rank (APPEND xs (CONS a ys)) c = SUC (LENGTH xs)`
    SUBST1_TAC THENL [ASM_MESON_TAC[LH_RANK_BLOCK]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC n - 1 = n`; EL_APPEND; LT_REFL; SUB_REFL; EL; HD] THEN
  ASM_MESON_TAC[]);;

let LH_GROUP_SIZE_TX = prove
 (`!tx e s cap items n v vs peers rows.
    lh_transaction lh_catalog e s cap tx (APPEND e items) /\
    MEM (lh_group n v vs peers rows) items ==>
    LENGTH rows = LENGTH (lh_rows vs)`,
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; APPEND_LCANCEL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[MEM; distinctness "lh_item"] THEN MESON_TAC[LH_BODY_ITEMS; distinctness "lh_item"];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_INSTALL_SPLIT) THEN
    ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT; LH_SKELETON_ITEMS;
       distinctness "lh_item"] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:lh_pack` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `p:lh_pack` (cases "lh_pack")) THEN
    DISCH_THEN(REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [LH_PUBLISH]) THEN
    REWRITE_TAC[MEM_APPEND; LH_STORED_SIGS; MEM_MAP; distinctness "lh_item";
      MEM; injectivity "lh_item"] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP; LH_ENUM; LENGTH_LIST_OF_SEQ];
    REWRITE_TAC[LH_DESIGNATE; APPEND_LCANCEL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    STRIP_TAC THEN ASM_MESON_TAC[LH_ROLE_ITEMS; distinctness "lh_item"];
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[MEM; distinctness "lh_item"] THEN MESON_TAC[LH_BODY_ITEMS; distinctness "lh_item"]]);;

let LH_RECORD_GROUP_SIZE = prove
 (`!bound e a n v vs peers rows.
    lh_step_check lh_catalog bound e a /\ MEM (lh_group n v vs peers rows) (lh_contribution a)
    ==> LENGTH rows = LENGTH (lh_rows vs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_BACKS]) THEN
  ASM_MESON_TAC[LH_GROUP_SIZE_TX; LH_RECORD_ITEMS; distinctness "lh_item"]);;

let LH_NAT_ROLE_TX = prove
 (`!tx e r cap items c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof lh_r_nat c) items ==> ?cs. tx = lh_designation lh_nat_roles cs`,
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; APPEND_LCANCEL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MESON_TAC[LH_BODY_ITEMS; MEM; distinctness "lh_item"];
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SPLIT) MP_TAC) THEN
    ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT; LH_SKELETON_ITEMS;
       distinctness "lh_item"] THEN MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"];
    REWRITE_TAC[LH_DESIGNATE; LH_BASE_DATA; APPEND_LCANCEL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[LH_NAT_ROLES; LH_BOOL_ROLES; MAP2; MEM;
       injectivity "lh_item"; distinctness "lh_role"] THEN MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[MEM; distinctness "lh_item"; injectivity "lh_item"] THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
      (MP_TAC o MATCH_MP LH_BODY_ITEMS)) THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_PRIM_SCHEME]) THEN
      UNDISCH_THEN `lh_r_nat = a0` (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[LH_QUOT_SCHEME; LH_OPS; MEM; distinctness "lh_role"; LH_PRESENT; ALL] THEN
      MESON_TAC[];
      REWRITE_TAC[distinctness "lh_item"]]]);;

let LH_NAT_REGISTRATION = prove
 (`!l limit. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_present e lh_nat_roles
    ==> ?nr. MEM (lh_block 0 [lh_nat_family (lh_id_of e lh_r_nat)
          (lh_id_of e lh_r_z) (lh_id_of e lh_r_s)] nr) e`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_LOCATE_CONTRIBUTION o CONJUNCT1 o REWRITE_RULE
    [LH_NAT_ROLES;LH_PRESENT; ALL]) THEN
  REWRITE_TAC[MEM] THEN DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  SUBGOAL_THEN `?cs. FST (a:lh_tx#lh_item list#(lh_item list)list) = lh_designation lh_nat_roles cs`
    STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_BACKS]) THEN
    ASM_MESON_TAC[LH_NAT_ROLE_TX; LH_RECORD_ITEMS; distinctness "lh_item"]; ALL_TAC] THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> MP_TAC(MATCH_MP LH_DESIGNATE_OUT (CONJ p q)))) THEN
  REWRITE_TAC[LH_DESIGNATE;LH_BASE_DATA;LH_NAT_ROLES;LH_BOOL_ROLES;CONS_11;distinctness "lh_role"] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`lh_record_run [] xs`;`lh_record_out (lh_record_run [] xs) a`;`lh_r_nat`;`lh_r_z`;
     `lh_r_s`;`a':num`;`z:num`;`s':num`] LH_ROLE_TRIPLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[distinctness "lh_role"]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_PROGRAM_APPEND]) THEN
  REWRITE_TAC[LH_PROGRAM; LH_RECORD_RUN] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[LH_STABLE_ROLES] o MATCH_MP LH_HISTORY_ROLES o
     CONJUNCT2 o CONJUNCT2) THEN DISCH_THEN(MP_TAC o SPEC `[lh_r_nat;lh_r_z;lh_r_s]`) THEN
  DISCH_TAC THEN STRIP_TAC THEN EXISTS_TAC `nr:num list` THEN
  MP_TAC(REWRITE_RULE[LH_INCLUDES] (SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `CONS (a:lh_tx#lh_item list#(lh_item list)list) ys`] LH_PREFIX_INCLUDES)) THEN
  REWRITE_TAC[LH_PROGRAM_APPEND; LH_RECORD_RUN] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `MEM (lh_block n fs nr) (lh_record_run [] xs)` THEN
  ASM_SIMP_TAC[LH_NAT_FAMILY; MEM]);;
