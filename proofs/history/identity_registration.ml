let LH_ROLE_PAIR = prove
 (`!e out i j a b.
    out = APPEND e (MAP2 lh_roleof [i;j] [a;b]) /\
    (!op d. MEM op [i;j] ==> ~MEM (lh_roleof op d) e) /\ ~(i = j)
    ==> ~lh_present e [i;j] /\ lh_present out [i;j] /\
        lh_id_of out i = a /\ lh_id_of out j = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!d. ~MEM (lh_roleof i d) e) /\ (!d. ~MEM (lh_roleof j d) e)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_PRESENT_EXISTS;LH_ID_OF;MAP2;MEM_APPEND;MEM;injectivity "lh_item"] THEN
  REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC SELECT_UNIQUE THEN GEN_TAC) THEN ASM_MESON_TAC[]);;

let LH_IDENTITY_FAMILY = new_definition
 `lh_identity_family a x =
    let ps = [lh_assume (lh_sort_tm (lh_param 0));lh_assume (lh_var 0)] in
    lh_fam a ps [lh_assume (lh_var 1)] lh_zero [lh_con x ps [] [lh_var 0]]`;;

let LH_IDENTITY_ROLE_TX = prove
 (`!tx e r cap items c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof lh_r_identity c) items ==> ?cs. tx = lh_designation [lh_r_identity;lh_r_refl] cs`,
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
      UNDISCH_THEN `lh_r_identity = a0` (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[LH_QUOT_SCHEME; LH_OPS; MEM; distinctness "lh_role"; LH_PRESENT; ALL] THEN
      MESON_TAC[];
      REWRITE_TAC[distinctness "lh_item"]]]);;

let LH_IDENTITY_REGISTRATION = prove
 (`!l limit. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_present e [lh_r_identity;lh_r_refl]
    ==> ?nr. MEM (lh_block 1 [lh_identity_family (lh_id_of e lh_r_identity)
          (lh_id_of e lh_r_refl)] nr) e`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_LOCATE_CONTRIBUTION o CONJUNCT1 o REWRITE_RULE
    [LH_NAT_ROLES;LH_PRESENT; ALL]) THEN
  REWRITE_TAC[MEM] THEN DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  SUBGOAL_THEN `?cs. FST (a:lh_tx#lh_item list#(lh_item list)list) = lh_designation [lh_r_identity;lh_r_refl] cs`
    STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_BACKS]) THEN
    ASM_MESON_TAC[LH_IDENTITY_ROLE_TX; LH_RECORD_ITEMS; distinctness "lh_item"]; ALL_TAC] THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> MP_TAC(MATCH_MP LH_DESIGNATE_OUT (CONJ p q)))) THEN
  REWRITE_TAC[LH_DESIGNATE;LH_BASE_DATA;LH_NAT_ROLES;LH_BOOL_ROLES;CONS_11;distinctness "lh_role"] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`lh_record_run [] xs`;`lh_record_out (lh_record_run [] xs) a`;`lh_r_identity`;`lh_r_refl`;
     `a':num`;`x:num`] LH_ROLE_PAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[distinctness "lh_role"]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_PROGRAM_APPEND]) THEN
  REWRITE_TAC[LH_PROGRAM; LH_RECORD_RUN] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[LH_STABLE_ROLES] o MATCH_MP LH_HISTORY_ROLES o
     CONJUNCT2 o CONJUNCT2) THEN DISCH_THEN(MP_TAC o SPEC `[lh_r_identity;lh_r_refl]`) THEN
  DISCH_TAC THEN STRIP_TAC THEN EXISTS_TAC `nr:num list` THEN
  MP_TAC(REWRITE_RULE[LH_INCLUDES] (SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `CONS (a:lh_tx#lh_item list#(lh_item list)list) ys`] LH_PREFIX_INCLUDES)) THEN
  REWRITE_TAC[LH_PROGRAM_APPEND; LH_RECORD_RUN] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `MEM (lh_block n fs nr) (lh_record_run [] xs)` THEN
  ASM_SIMP_TAC[LH_IDENTITY_FAMILY; LET_DEF; LET_END_DEF; MEM]);;
