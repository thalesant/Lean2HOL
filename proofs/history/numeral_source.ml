(* Either designation refers to a previously installed positive,
   closed family. No ordering between the two designations is needed. *)
let LH_NUMERAL_SOURCE = new_definition
 `lh_numeral_source e c <=>
   ?cs nr. MEM (lh_block 0 [lh_fam c [] [] (lh_succ lh_zero) cs] nr) e`;;

(* Use the same transaction inversion for the bare owner and for the
   closure of its fields. The latter proof retains the constructor list. *)
let lh_numeral_transaction_tac description finish =
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; APPEND_LCANCEL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MESON_TAC[LH_BODY_ITEMS; MEM; distinctness "lh_item"];
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SPLIT) MP_TAC) THEN
    ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT; LH_SKELETON_ITEMS;
       distinctness "lh_item"] THEN MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"];
    REWRITE_TAC[LH_DESIGNATE; LH_BASE_DATA; APPEND_LCANCEL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[LH_NAT_ROLES; LH_BOOL_ROLES; MAP2; MEM;
       injectivity "lh_item"; distinctness "lh_role"] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (DISJ_CASES_THEN SUBST1_TAC)) THEN
    REWRITE_TAC[distinctness "lh_role"; description] THEN
    DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC `MEM (lh_block n fs nr) e` THEN
    ASM_REWRITE_TAC[] THEN finish;
    DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[MEM; distinctness "lh_item"; injectivity "lh_item"] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
      (MP_TAC o MATCH_MP LH_BODY_ITEMS)) ASSUME_TAC) THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_PRIM_SCHEME]) THEN
      SUBGOAL_THEN `a0 = lh_r_nat \/ a0 = lh_r_bool` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[LH_QUOT_SCHEME; LH_OPS; MEM; distinctness "lh_role"];
      REWRITE_TAC[distinctness "lh_item"]]];;

let lh_numeral_program_tac description transaction =
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROGRAM; LH_RECORD_RUN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `cap:num` THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN (mk_imp
    (`MEM (lh_roleof op c) e \/ MEM (lh_roleof op c) (lh_contribution h)`,
     lhs(concl(SPEC_ALL description)))) MP_TAC THENL
   [DISCH_THEN DISJ_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_BACKS]) THEN
    ASM_MESON_TAC[transaction; LH_RECORD_ITEMS; distinctness "lh_item"];
    REWRITE_TAC[description; MEM_APPEND] THEN MESON_TAC[]];;

let LH_NUMERAL_TRANSACTION = prove
 (`!tx e r cap items op c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof op c) items /\ (op = lh_r_nat \/ op = lh_r_bool)
    ==> lh_numeral_source e c`,
  lh_numeral_transaction_tac LH_NUMERAL_SOURCE (MESON_TAC[]));;

let LH_NUMERAL_PROGRAM = prove
 (`!l cap e. lh_program lh_catalog cap e l /\
    (!op c. MEM (lh_roleof op c) e /\ (op = lh_r_nat \/ op = lh_r_bool)
       ==> lh_numeral_source e c)
    ==> !op c. MEM (lh_roleof op c) (lh_record_run e l) /\
               (op = lh_r_nat \/ op = lh_r_bool)
            ==> lh_numeral_source (lh_record_run e l) c`,
  lh_numeral_program_tac LH_NUMERAL_SOURCE LH_NUMERAL_TRANSACTION);;
