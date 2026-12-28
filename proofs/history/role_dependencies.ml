let LH_OP_TRANSACTION = prove
 (`!tx e r cap items op c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof op c) items /\ MEM op lh_ops
    ==> lh_present e lh_nat_roles /\ (lh_compare op ==> lh_present e lh_bool_roles)`,
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; APPEND_LCANCEL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MESON_TAC[LH_BODY_ITEMS; MEM; distinctness "lh_item"];
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SPLIT) MP_TAC) THEN
    ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT; LH_SKELETON_ITEMS;
       distinctness "lh_item"] THEN MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"];
    REWRITE_TAC[LH_DESIGNATE; LH_BASE_DATA; APPEND_LCANCEL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[LH_NAT_ROLES; LH_BOOL_ROLES; MAP2; MEM; injectivity "lh_item"] THEN
    REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_OPS;MEM;distinctness "lh_role"]) THEN ASM_MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[MEM; distinctness "lh_item"; injectivity "lh_item"] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
      (MP_TAC o MATCH_MP LH_BODY_ITEMS)) ASSUME_TAC) THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_PRIM_SCHEME]) THEN
      UNDISCH_THEN `op:lh_role = a0` SUBST_ALL_TAC THEN
      REWRITE_TAC[LH_QUOT_SCHEME] THEN STRIP_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[LH_OPS;MEM;distinctness "lh_role"]) THEN ASM_MESON_TAC[];
      REWRITE_TAC[distinctness "lh_item"]]]);;

let LH_OP_DEPENDENCY = prove
 (`!l cap op. let e = lh_record_run [] l in
    lh_program lh_catalog cap [] l /\ MEM op lh_ops /\ lh_present e [op]
    ==> lh_present e lh_nat_roles /\ (lh_compare op ==> lh_present e lh_bool_roles)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[LH_PRESENT; ALL] o check
    (fun th -> is_comb(concl th) && rand(concl th) = `[op:lh_role]`)) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[MEM] o MATCH_MP LH_LOCATE_CONTRIBUTION) THEN
  DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LH_STABLE_ROLES] o MATCH_MP LH_PREFIX_ROLES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_BACKS]) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> ASSUME_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] LH_RECORD_ITEMS)
    p |> fun th -> MATCH_MP th q |> REWRITE_RULE[distinctness "lh_item"]))) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> FIRST_ASSUM(fun r ->
    STRIP_ASSUME_TAC(MATCH_MP LH_OP_TRANSACTION (CONJ p (CONJ q r)))))) THEN
  ASM_SIMP_TAC[]);;

let LH_OFLIST_TRANSACTION = prove
 (`!tx e r cap items c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof lh_r_oflist c) items ==> lh_present e [lh_r_list;lh_r_nil;lh_r_cons]`,
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; APPEND_LCANCEL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MESON_TAC[LH_BODY_ITEMS; MEM; distinctness "lh_item"];
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SPLIT) MP_TAC) THEN
    ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT; LH_SKELETON_ITEMS;
       distinctness "lh_item"] THEN MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"];
    REWRITE_TAC[LH_DESIGNATE; LH_BASE_DATA; APPEND_LCANCEL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[LH_NAT_ROLES; LH_BOOL_ROLES; MAP2; MEM;
       injectivity "lh_item"; distinctness "lh_role"];
    DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[MEM; distinctness "lh_item"; injectivity "lh_item"] THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
      (MP_TAC o MATCH_MP LH_BODY_ITEMS)) THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_PRIM_SCHEME]) THEN
      UNDISCH_THEN `lh_r_oflist = a0` (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[LH_QUOT_SCHEME; LH_OPS; MEM; distinctness "lh_role"; LH_PRESENT; ALL] THEN
      MESON_TAC[];
      REWRITE_TAC[distinctness "lh_item"]]]);;

let LH_OFLIST_PROGRAM = prove
 (`!l cap e. lh_program lh_catalog cap e l /\
    (!c. MEM (lh_roleof lh_r_oflist c) e ==> lh_present e [lh_r_list;lh_r_nil;lh_r_cons])
    ==> !c. MEM (lh_roleof lh_r_oflist c) (lh_record_run e l)
            ==> lh_present (lh_record_run e l) [lh_r_list;lh_r_nil;lh_r_cons]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROGRAM; LH_RECORD_RUN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `cap:num` THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_present e [lh_r_list;lh_r_nil;lh_r_cons]` MP_TAC THENL
   [FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_BACKS]) THEN
    ASM_MESON_TAC[LH_OFLIST_TRANSACTION; LH_RECORD_ITEMS; distinctness "lh_item"];
    REWRITE_TAC[LH_PRESENT_EXISTS; MEM_APPEND] THEN MESON_TAC[]]);;

let LH_LIST_NO_TEXT = prove
 (`!l limit out cs.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_designate e [lh_r_list;lh_r_nil;lh_r_cons] cs out
    ==> ~lh_present out lh_text_roles`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `lh_r_oflist` o last o CONJUNCTS o MATCH_MP LH_DESIGNATE_STABLE) THEN
  REWRITE_TAC[MEM; distinctness "lh_role"] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`[]:lh_item list`]
    LH_OFLIST_PROGRAM) THEN ASM_REWRITE_TAC[MEM] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_DESIGNATE]) THEN
  REWRITE_TAC[LH_TEXT_ROLES; LH_PRESENT; ALL; MEM] THEN ASM_MESON_TAC[]);;
