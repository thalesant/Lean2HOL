let LH_BASE_ROLE = new_definition
 `lh_base_role op <=> MEM op (APPEND lh_nat_roles (APPEND lh_bool_roles
    [lh_r_list;lh_r_nil;lh_r_cons;lh_r_identity;lh_r_refl]))`;;

let LH_BUILTIN_ROLE_TX = prove
 (`!tx e r cap items op c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof op c) items /\ ~lh_base_role op
    ==> ?n t b. tx = lh_builtin op c n t b`,
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; APPEND_LCANCEL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MESON_TAC[LH_BODY_ITEMS; MEM; distinctness "lh_item"];
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SPLIT) MP_TAC) THEN
    ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT; LH_SKELETON_ITEMS;
       distinctness "lh_item"] THEN MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"];
    REWRITE_TAC[LH_DESIGNATE; LH_BASE_DATA; APPEND_LCANCEL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[LH_BASE_ROLE; MEM_APPEND; LH_NAT_ROLES; LH_BOOL_ROLES; MAP2; MEM;
       injectivity "lh_item"] THEN MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[MEM; distinctness "lh_item"; injectivity "lh_item"] THEN
    MESON_TAC[LH_BODY_ITEMS; distinctness "lh_item"]]);;

let LH_BUILTIN_ORIGIN = prove
 (`!l limit op c.
    lh_program lh_catalog limit [] l /\ MEM (lh_roleof op c) (lh_record_run [] l) /\
    ~lh_base_role op
    ==> ?xs a ys n t b. l = APPEND xs (CONS a ys) /\
        FST a = lh_builtin op c n t b /\ lh_step_check lh_catalog limit (lh_record_run [] xs) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_LOCATE_CONTRIBUTION) THEN
  REWRITE_TAC[MEM] THEN DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  MAP_EVERY EXISTS_TAC [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `a:lh_tx#lh_item list#(lh_item list)list`;`ys:(lh_tx#lh_item list#(lh_item list)list)list`] THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[LH_BACKS]) THEN
  ASM_MESON_TAC[LH_BUILTIN_ROLE_TX; LH_RECORD_ITEMS; distinctness "lh_item"]);;

let LH_BUILTIN_READS = prove
 (`!xs limit a op c n t b s.
    let e = lh_record_run [] xs in
    lh_program lh_catalog limit [] xs /\ lh_prepared e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_builtin op c n t b /\ lh_backs e a s
    ==> lh_prim_scheme e op n t /\ (!i. ~MEM (lh_roleof op i) e) /\
        lh_reads (lh_vocab e) s t`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_BACKS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `lh_transaction lh_catalog (lh_record_run [] xs) s
     (lh_select_cap (lh_record_run [] xs) a) (FST a)
     (APPEND (lh_record_run [] xs) (FST (SND a)))` THEN
   ASM_REWRITE_TAC[LH_TRANSACTION;LH_ORDINARY_OK;LH_FORM;LH_TYPE_EQ] THEN
   DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
   ASM_REWRITE_TAC[] THEN
   FIRST_X_ASSUM(X_CHOOSE_THEN `u:lh_level` STRIP_ASSUME_TAC) THEN
   SUBGOAL_THEN `lh_known (lh_record_run [] xs) s
      (lh_derives (lh_record_run [] xs) n s (lh_select_cap (lh_record_run [] xs) a))`
     ASSUME_TAC THENL
    [MATCH_MP_TAC LH_DERIVATION_SUPPORT THEN CONJ_TAC THENL
      [ASM_MESON_TAC[LH_PROGRAM_NAMES]; ALL_TAC] THEN
     CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[LH_PROGRAM_NAMES]] THEN
     ASM_MESON_TAC[LH_PREPARED];
     ASM_MESON_TAC[LH_KNOWN_EQ]]);;
