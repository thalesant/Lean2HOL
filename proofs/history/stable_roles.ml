(* Once a role is present, even the set from which its identifier
   is chosen stays fixed. This uses no uniqueness premise. *)
let LH_ROLE_ONCE = prove
 (`!tx e r cap items op c i.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof op c) items ==> ~MEM (lh_roleof op i) e`,
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; APPEND_LCANCEL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MESON_TAC[LH_BODY_ITEMS; MEM; distinctness "lh_item"];
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SPLIT) MP_TAC) THEN
    ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT; LH_SKELETON_ITEMS;
       distinctness "lh_item"] THEN MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"];
    REWRITE_TAC[LH_DESIGNATE; LH_BASE_DATA; APPEND_LCANCEL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`op:lh_role`;`i:num`]) THEN
    ASM_REWRITE_TAC[LH_NAT_ROLES; LH_BOOL_ROLES; MEM; MAP2; injectivity "lh_item"] THEN MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[MEM; distinctness "lh_item"; injectivity "lh_item"] THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC (MP_TAC o MATCH_MP LH_BODY_ITEMS)) THEN
    ASM_REWRITE_TAC[distinctness "lh_item"]]);;

let LH_RETAIN_ROLE = prove
 (`!l cap e op i. lh_program lh_catalog cap e l /\ MEM (lh_roleof op i) e
    ==> !c. MEM (lh_roleof op c) (lh_record_run e l) <=> MEM (lh_roleof op c) e`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROGRAM; LH_RECORD_RUN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c. MEM (lh_roleof op c) (lh_record_out e h) <=> MEM (lh_roleof op c) e`
    ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN
    FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_BACKS]) THEN
    SUBGOAL_THEN `~MEM (lh_roleof op c) (lh_contribution h)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[LH_ROLE_ONCE; LH_RECORD_ITEMS; distinctness "lh_item"];
    FIRST_X_ASSUM(MP_TAC o SPECL [`cap:num`;`lh_record_out e h`;`op:lh_role`;`i:num`]) THEN
    ASM_REWRITE_TAC[]]);;

let LH_STABLE_ROLES = new_definition
 `lh_stable_roles old e <=>
    (!ks. lh_present old ks ==> lh_present e ks) /\
    (!ks op. lh_present old ks /\ MEM op ks ==> lh_id_of e op = lh_id_of old op)`;;

let LH_HISTORY_ROLES = prove
 (`!l cap e. lh_program lh_catalog cap e l ==> lh_stable_roles e (lh_record_run e l)`,
  REWRITE_TAC[LH_STABLE_ROLES; LH_PRESENT_EXISTS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_RETAIN_ROLE]; REPEAT GEN_TAC THEN STRIP_TAC] THEN
  REWRITE_TAC[LH_ID_OF] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  ASM_MESON_TAC[LH_RETAIN_ROLE]);;

let LH_PREFIX_ROLES = prove
 (`!xs ys cap. lh_program lh_catalog cap [] (APPEND xs ys) ==>
      lh_stable_roles (lh_record_run [] xs) (lh_record_run [] (APPEND xs ys))`,
  REWRITE_TAC[LH_PROGRAM_APPEND] THEN MESON_TAC[LH_HISTORY_ROLES]);;
