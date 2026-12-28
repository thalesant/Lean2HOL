let LH_DESIGNATE_NUMBERS = prove
 (`!k:num->A->bool w l limit out cs.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_designate e lh_nat_roles cs out /\
    lh_has_arithmetic k w e /\ ~lh_present e lh_nat_roles /\
    (?en. lh_numbers k (lh_number_table k w out) out en)
    ==> lh_has_arithmetic k (lh_number_table k w out) out`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ROLE_EXCEPT o last o CONJUNCTS o
    MATCH_MP LH_DESIGNATE_STABLE) THEN
  SUBGOAL_THEN `~lh_present out lh_text_roles` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LH_NAT_ROLES; LH_TEXT_ROLES; MEM; ALL; distinctness "lh_role"] THEN
    ASM_MESON_TAC[LH_TEXT_NAT;LH_TEXT_ROLES]; ALL_TAC] THEN
  SUBGOAL_THEN `!op. MEM op lh_ops ==> ~lh_present out [op]` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~MEM op lh_nat_roles` ASSUME_TAC THENL
     [UNDISCH_TAC `MEM op lh_ops` THEN REWRITE_TAC[LH_OPS; MEM; LH_NAT_ROLES] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[distinctness "lh_role"]; ALL_TAC] THEN
    ASM_SIMP_TAC[ALL] THEN ASM_MESON_TAC[REWRITE_RULE[LET_DEF;LET_END_DEF] LH_OP_DEPENDENCY];
    ALL_TAC] THEN
  SUBGOAL_THEN `?bt. lh_present out lh_bool_roles ==>
    lh_booleans k (lh_number_table (k:num->A->bool) w out) out bt` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_HAS_ARITHMETIC]) THEN
    ASM_SIMP_TAC[LH_BOOLEANS; LH_NUMBER_EQUATIONS; LH_VAL; LH_BOOL_ROLES; LH_NAT_ROLES;
      MEM; ALL; distinctness "lh_role"; LH_NUMBER_TABLE];
    REWRITE_TAC[LH_HAS_ARITHMETIC] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    MAP_EVERY EXISTS_TAC [`en:num->A`;`bt:bool->A`] THEN
    ASM_REWRITE_TAC[LH_OPERATIONS] THEN ASM_MESON_TAC[]]);;

let LH_DESIGNATE_BOOLEANS = prove
 (`!k:num->A->bool w l limit out cs.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_designate e lh_bool_roles cs out /\
    lh_has_arithmetic k w e /\ ~lh_present e lh_bool_roles /\
    (?bt. lh_booleans k w out bt)
    ==> lh_has_arithmetic k w out`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ROLE_EXCEPT o last o CONJUNCTS o
    MATCH_MP LH_DESIGNATE_STABLE) THEN
  REWRITE_TAC[LH_HAS_ARITHMETIC] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `lh_present (lh_record_run [] l) lh_nat_roles` ASSUME_TAC THENL
   [UNDISCH_TAC `lh_present out lh_nat_roles` THEN
    ASM_SIMP_TAC[LH_NAT_ROLES; ALL; LH_BOOL_ROLES; MEM; distinctness "lh_role"]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [LH_HAS_ARITHMETIC]) THEN
  ASM_REWRITE_TAC[LH_OPERATIONS] THEN
  DISCH_THEN(X_CHOOSE_THEN `en:num->A` (X_CHOOSE_THEN `old:bool->A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`en:num->A`;`bt:bool->A`] THEN
  REWRITE_TAC[LH_OPERATIONS] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_NUMBERS]) THEN
    ASM_SIMP_TAC[LH_NUMBERS; LH_VAL; LH_BOOL_ROLES; MEM; distinctness "lh_role"];
    ASM_REWRITE_TAC[];
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~MEM op lh_bool_roles` ASSUME_TAC THENL
     [UNDISCH_TAC `MEM op lh_ops` THEN REWRITE_TAC[LH_OPS; MEM; LH_BOOL_ROLES] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[distinctness "lh_role"]; ALL_TAC] THEN
    SUBGOAL_THEN `lh_present (lh_record_run [] l) [op]` ASSUME_TAC THENL
     [UNDISCH_TAC `lh_present out [op]` THEN ASM_SIMP_TAC[ALL]; ALL_TAC] THEN
    SUBGOAL_THEN `~lh_compare op` ASSUME_TAC THENL
     [ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OP_DEPENDENCY]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `op:lh_role` o check (fun th ->
      is_imp(snd(dest_forall(concl th))) && is_conj(lhand(snd(dest_forall(concl th)))))) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE (RAND_CONV) [LH_COMPARE]) THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[LH_VAL; LH_RESULT];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `lh_present (lh_record_run [] l) lh_text_roles`)) THEN
    ASM_SIMP_TAC[LH_TEXT_ROLES; ALL; LH_STRINGS; LH_SCALAR_LIST; LH_LIST_AT_CHAR;
      LH_VAL; LH_BOOL_ROLES; MEM; distinctness "lh_role"]]);;

let LH_OTHER_DESIGNATIONS = prove
 (`!k:num->A->bool w l limit out ks cs.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_designate e ks cs out /\
    lh_has_arithmetic k w e /\ ~(ks = lh_nat_roles) /\ ~(ks = lh_bool_roles)
    ==> lh_has_arithmetic k w out`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ROLE_EXCEPT o last o CONJUNCTS o
    MATCH_MP LH_DESIGNATE_STABLE) THEN
  SUBGOAL_THEN `ks = [lh_r_list;lh_r_nil;lh_r_cons] \/ ks = [lh_r_identity;lh_r_refl]`
    ASSUME_TAC THENL [ASM_MESON_TAC[LH_DESIGNATE; LH_BASE_DATA]; ALL_TAC] THEN
  SUBGOAL_THEN `!op. MEM op lh_ops ==> ~MEM op ks` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[LH_OPS; MEM] THEN STRIP_TAC THEN
    FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[MEM; distinctness "lh_role"];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_HAS_ARITHMETIC]) THEN
  REWRITE_TAC[LH_HAS_ARITHMETIC] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `lh_present (lh_record_run [] l) lh_bool_roles`)) THEN
    FIRST_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[LH_BOOL_ROLES;LH_BOOLEANS;LH_VAL;ALL;MEM;distinctness "lh_role"];
    DISCH_TAC] THEN
  SUBGOAL_THEN `lh_present (lh_record_run [] l) lh_nat_roles` ASSUME_TAC THENL
   [UNDISCH_TAC `lh_present out lh_nat_roles` THEN FIRST_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[LH_NAT_ROLES;ALL;MEM;distinctness "lh_role"]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `lh_present (lh_record_run [] l) lh_nat_roles`)) THEN
  ASM_REWRITE_TAC[LH_OPERATIONS] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`en:num->A`;`bt:bool->A`] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_NUMBERS]) THEN
    FIRST_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[LH_NAT_ROLES;LH_NUMBERS;LH_VAL;MEM;distinctness "lh_role"];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `lh_present (lh_record_run [] l) lh_bool_roles` && not(is_exists(rand(concl th))))) THEN
    FIRST_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[LH_BOOL_ROLES;LH_BOOLEANS;LH_VAL;ALL;MEM;distinctness "lh_role"];
    GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `op:lh_role` o check (fun th ->
      is_imp(snd(dest_forall(concl th))) && is_conj(lhand(snd(dest_forall(concl th)))))) THEN
    UNDISCH_TAC `lh_present out [op]` THEN ASM_SIMP_TAC[LH_VAL;ALL];
    FIRST_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_LIST_NO_TEXT];
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `lh_present (lh_record_run [] l) lh_text_roles`)) THEN
      ASM_SIMP_TAC[LH_TEXT_ROLES; ALL; LH_STRINGS; LH_SCALAR_LIST; LH_LIST_AT_CHAR;
        LH_VAL; MEM; distinctness "lh_role"]]]);;

let LH_ROLE_UPDATE = new_definition
 `lh_role_update (k:num->A->bool) e w a =
    if ?cs. FST (a:lh_tx#lh_item list#(lh_item list)list) = lh_designation lh_nat_roles cs
    then lh_number_table k w (lh_record_out e a)
    else w`;;

let LH_ASSIGNED_ROLES = prove
 (`!k:num->A->bool raw next limit l a ks cs.
    let handler = lh_block_handler k next in
    let w = lh_prefix_table k raw handler l and e = lh_record_run [] l in
    let out = lh_record_out e a and v = lh_role_update k e w a in
    lh_realized_prefix k raw handler limit l /\ lh_has_arithmetic k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_designation ks cs
    ==> lh_agrees (lh_vocab e) w v /\ lh_has_arithmetic k v out`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> ASSUME_TAC(MATCH_MP LH_DESIGNATE_OUT (CONJ p q)))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[LH_PREFIX_READY] o
    CONJUNCT1 o GEN_REWRITE_RULE I [LH_REALIZED_PREFIX]) THEN
  let args = [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`;
    `limit:num`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;`cs:num list`;
    `lh_record_out (lh_record_run [] l) a`] in
  let use th = MP_TAC(ISPECL args (REWRITE_RULE[LET_DEF;LET_END_DEF] th)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC in
  ASM_REWRITE_TAC[LH_ROLE_UPDATE; injectivity "lh_tx"; RIGHT_EXISTS_AND_THM; EXISTS_REFL; MESON[] `?x:A. a = x`] THEN
  ASM_CASES_TAC `ks = lh_nat_roles` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN use LH_NAT_DESIGNATION THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_DESIGNATE_NUMBERS) THEN
    MAP_EVERY EXISTS_TAC [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`cs:num list`] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[LH_AGREES_REFL]] THEN
  ASM_CASES_TAC `ks = lh_bool_roles` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN use LH_BOOL_DESIGNATION THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_DESIGNATE_BOOLEANS) THEN
    MAP_EVERY EXISTS_TAC [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`cs:num list`] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_OTHER_DESIGNATIONS) THEN
    MAP_EVERY EXISTS_TAC [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
      `ks:lh_role list`;`cs:num list`] THEN ASM_REWRITE_TAC[]]);;
