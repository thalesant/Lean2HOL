let LH_STABLE_VALUE = prove
 (`!old e w:lh_symbol->A list->A v ks op.
    lh_stable_roles old e /\ lh_agrees (lh_vocab old) v w /\ lh_present old ks /\ MEM op ks
    ==> lh_val v e op = lh_val w old op`,
  REWRITE_TAC[LH_VAL; LH_STABLE_ROLES; LH_AGREES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_id_of e op = lh_id_of old op` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; AP_THM_TAC THEN FIRST_ASSUM MATCH_MP_TAC] THEN
  REWRITE_TAC[LH_VOCAB; IN_ELIM_THM] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`op:lh_role`;`lh_id_of old op`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_PRESENT; GSYM ALL_MEM]) THEN ASM_SIMP_TAC[]);;

let LH_SCOPE_NUM_MASK = prove
 (`!old e exp w:lh_symbol->A list->A v k.
    lh_stable_roles old e /\ lh_agrees (lh_vocab old) v w /\ lh_static old exp
    ==> lh_present exp lh_nat_roles ==> lh_num_mask k w exp (lh_role_mask k v e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_STATIC_ROLES) THEN
  ASM_REWRITE_TAC[LH_NUM_MASK; LH_ROLE_MASK; LH_VAL] THEN REWRITE_TAC[GSYM LH_VAL] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_STABLE_ROLES]) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`old:lh_item list`;`e:lh_item list`;`w:lh_symbol->A list->A`;
      `v:lh_symbol->A list->A`;`lh_nat_roles`;`lh_r_nat`] LH_STABLE_VALUE);
    DISCH_TAC THEN MP_TAC(ISPECL [`old:lh_item list`;`e:lh_item list`;`w:lh_symbol->A list->A`;
      `v:lh_symbol->A list->A`;`lh_bool_roles`;`lh_r_bool`] LH_STABLE_VALUE)] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[LH_NAT_ROLES; LH_BOOL_ROLES; MEM] THEN
    ASM_MESON_TAC[LH_NAT_ROLES; LH_BOOL_ROLES]; DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]));;

let LH_STABLE_TEXT = prove
 (`!old e exp ns.
    lh_stable_roles old e /\ lh_static old exp /\ lh_present exp lh_text_roles
    ==> lh_present old lh_text_roles /\ lh_present e lh_text_roles /\
        lh_apply (lh_sym e lh_r_oflist) (lh_chars e ns) =
        lh_apply (lh_sym old lh_r_oflist) (lh_chars old ns) /\
        lh_apply (lh_sym exp lh_r_oflist) (lh_chars exp ns) =
        lh_apply (lh_sym old lh_r_oflist) (lh_chars old ns)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_STATIC_ROLES) THEN
  SUBGOAL_THEN `lh_present old lh_text_roles` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_STABLE_ROLES]) THEN
  SUBGOAL_THEN `!op. MEM op lh_text_roles ==> lh_id_of e op = lh_id_of old op`
    (ASSUME_TAC o REWRITE_RULE[LH_TEXT_ROLES; MEM]) THENL
   [ASM_MESON_TAC[]; ASM_SIMP_TAC[LH_CHARS; LH_SYM]]);;
