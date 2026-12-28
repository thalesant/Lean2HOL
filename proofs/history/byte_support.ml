(* Text may mention arbitrary scalar numerals. The ofNat builtin
   requires the entire Nat designation before it can be issued. *)
let LH_OFNAT_TRANSACTION = prove
 (`!tx e r cap items c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof lh_r_ofnat c) items ==> lh_present e lh_nat_roles`,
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
      UNDISCH_THEN `lh_r_ofnat = a0` (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[LH_QUOT_SCHEME; distinctness "lh_role"; LH_PRESENT; ALL] THEN
      MESON_TAC[];
      REWRITE_TAC[distinctness "lh_item"]]]);;

let LH_OFNAT_PROGRAM = prove
 (`!l cap e. lh_program lh_catalog cap e l /\
    (!c. MEM (lh_roleof lh_r_ofnat c) e ==> lh_present e lh_nat_roles)
    ==> !c. MEM (lh_roleof lh_r_ofnat c) (lh_record_run e l)
            ==> lh_present (lh_record_run e l) lh_nat_roles`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROGRAM; LH_RECORD_RUN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `cap:num` THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_present e lh_nat_roles` MP_TAC THENL
   [FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_BACKS]) THEN
    ASM_MESON_TAC[LH_OFNAT_TRANSACTION; LH_RECORD_ITEMS; distinctness "lh_item"];
    REWRITE_TAC[LH_PRESENT_EXISTS; MEM_APPEND] THEN MESON_TAC[]]);;

let LH_TEXT_NAT = prove
 (`!l cap. lh_program lh_catalog cap [] l /\
    lh_present (lh_record_run [] l) lh_text_roles ==>
    lh_present (lh_record_run [] l) lh_nat_roles`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`cap:num`;
                `[]:lh_item list`] LH_OFNAT_PROGRAM) THEN
  ASM_REWRITE_TAC[MEM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_TEXT_ROLES; LH_PRESENT; ALL]) THEN
  REWRITE_TAC[LH_PRESENT] THEN ASM_MESON_TAC[]);;

let LH_CHARS_SUPPORT = prove
 (`!e r. lh_present e lh_nat_roles /\ lh_present e lh_text_roles ==>
    !ns. lh_reads (lh_vocab e) r (lh_chars e ns) /\
         lh_scope 0 (lh_chars e ns) /\ lh_params (lh_chars e ns) = {}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[LH_PRIM_SUPPORT] (SPEC `e:lh_item list` LH_PRIM_VOCAB)) THEN
  ASM_REWRITE_TAC[MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_present e [lh_r_char] /\ lh_present e [lh_r_ofnat]` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_TEXT_ROLES; LH_PRESENT; ALL]) THEN
    ASM_REWRITE_TAC[LH_PRESENT; ALL]; ALL_TAC] THEN
  REWRITE_TAC[LH_CHARS; LH_CALL; LH_APPS; LH_SYM] THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[ITLIST; LH_CALL; LH_APPS; LH_SYM; LH_READS; LH_SCOPE; LH_PARAMS;
    MAP; LH_LEVAL; LH_COLLECT; set_of_list; IMAGE_CLAUSES; LH_LVARS;
    UNIONS_0; UNIONS_INSERT; UNION_EMPTY]);;

let LH_BYTE_SUPPORT = prove
 (`!l cap r bs.
    let e = lh_record_run [] l in
    let t = lh_apply (lh_sym e lh_r_oflist) (lh_chars e (lh_scalars bs)) in
    lh_program lh_catalog cap [] l /\ lh_present e lh_text_roles ==>
    lh_reads (lh_vocab e) r t /\ lh_scope 0 t /\ lh_uscope 0 t`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_present (lh_record_run [] l) lh_nat_roles` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_TEXT_NAT]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[LH_PRIM_SUPPORT] (SPEC `lh_record_run [] l` LH_PRIM_VOCAB)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `lh_present (lh_record_run [] l) [lh_r_oflist]` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_TEXT_ROLES; LH_PRESENT; ALL]) THEN
    ASM_REWRITE_TAC[LH_PRESENT; ALL]; ALL_TAC] THEN
  MP_TAC(SPECL [`lh_record_run [] l`;`r:num->num`] LH_CHARS_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `lh_scalars bs`) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[LH_SYM; LH_READS; LH_SCOPE; LH_USCOPE; LH_PARAMS;
    MAP; LH_COLLECT; set_of_list; IMAGE_CLAUSES; UNIONS_0; UNION_EMPTY; NOT_IN_EMPTY]);;
