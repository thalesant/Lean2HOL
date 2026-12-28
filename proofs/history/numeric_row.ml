let LH_NUMERIC_CARRIER = prove
 (`!k:num->A->bool v w y l bound old f j m r cap levels t a.
    let public = lh_record_run [] l in
    lh_program lh_catalog bound [] l /\ lh_includes old public /\ lh_register old /\
    lh_agrees (lh_vocab old) v w /\ lh_keeps_ctor k y old f j /\
    lh_keeps_ctor k v public f j /\ lh_numeric_owner public (lh_name f) /\
    lh_decl old m r cap (lh_cname (EL j (lh_ctors f))) levels t /\
    a IN lh_el k (w (lh_global (lh_name f) (MAP (lh_leval r) levels)) [])
    ==> lh_role_mask k v public a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_decl (lh_record_run [] l) m r cap (lh_cname (EL j (lh_ctors f))) levels t`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_INCLUDES; LH_DECL; LH_INSTANCE_OK]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;
    `bound:num`;`m:num`;`r:num->num`;`cap:num`;`f:lh_family`;`j:num`;`levels:lh_level list`;`t:lh_term`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_NUMERIC_KEY)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`old:lh_item list`;
    `f:lh_family`;`j:num`;`m:num`;`r:num->num`;`cap:num`;`[]:lh_level list`;`t:lh_term`]
    LH_SUPPLIED_HEADER_KEY) THEN ASM_REWRITE_TAC[MAP] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAP; LH_NUMERIC_OWNER]) THEN
  REWRITE_TAC[LH_ROLE_MASK;LH_VAL] THEN ASM_MESON_TAC[LH_AGREES]);;

let LH_NUMERIC_ROW = prove
 (`!k:num->A->bool u w y l bound old e m r cap n v vs peers rows i z j
     p g d levels qs xs js b a carrier.
    let public = lh_record_run [] l and view = EL i vs in
    let f = lh_owner view and c = lh_row_ctor vs z in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\
    lh_program lh_catalog bound [] l /\ lh_includes old public /\
    lh_register old /\ lh_indexed old /\ lh_static old e /\
    lh_agrees (lh_vocab old) u w /\ lh_ctor_data k y old /\ lh_ctor_data k u public /\
    MEM (lh_group n v vs peers rows) old /\ lh_row_at vs i z j /\
    LENGTH qs = LENGTH (lh_pars f) /\ LENGTH js = LENGTH (lh_indices (lh_spec view)) /\
    lh_prefix e m r cap p g (lh_cname c) levels (APPEND qs xs) b /\
    carrier = lh_call (lh_name f) levels (APPEND qs js) /\ lh_has p g a carrier /\
    lh_numeric_owner public (lh_name f)
    ==> lh_role_mask k u public (lh_eval k w r d a) /\
        LENGTH (lh_ctors (lh_spec view)) = 2`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let gr = `lh_group n v vs peers rows` and l = `l:(lh_tx#lh_item list#(lh_item list)list)list`
  and group = [`n:num`;`v:lh_level`;`vs:lh_view list`;`peers:num list`;`rows:lh_term list`] in
  ASSUME_TAC(MATCH_MP (SPEC gr (REWRITE_RULE[LH_INCLUDES] (ASSUME
    `lh_includes old (lh_record_run [] l)`))) (ASSUME `MEM (lh_group n v vs peers rows) old`)) THEN
  MP_TAC(ISPECL ([l;`bound:num`] @ group @ [`i:num`;`z:num`;`j:num`])
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_DIMENSIONS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_nominal (lh_record_run [] l) (EL i vs) /\ lh_nominal old (EL i vs)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[LH_REGISTERED_VIEW;LH_ROW_BOUNDS];
     ASM_MESON_TAC[LH_REGISTER; ALL_EL; LH_ROW_BOUNDS]]; ALL_TAC] THEN
  MP_TAC(ISPECL [l;`bound:num`;`EL i (vs:lh_view list)`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_NUMERIC_VIEW)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `qs = ([]:lh_term list) /\ js = ([]:lh_term list)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH; LENGTH_EQ_NIL]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_named old (lh_cname (lh_row_ctor vs z))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_ROW_NAMED]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `t:lh_term` STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX]) THEN
  SUBGOAL_THEN `lh_decl old m r cap (lh_cname (EL j (lh_ctors (lh_owner (EL i vs))))) levels t`
    ASSUME_TAC THENL [ASM_MESON_TAC[LH_STATIC]; ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_NUMERIC_CARRIER) THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;`bound:num`;
    `old:lh_item list`;`lh_owner (EL i vs)`;`j:num`;`m:num`;`r:num->num`;`cap:num`;`levels:lh_level list`;`t:lh_term`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC)
  THENL [ASM_MESON_TAC[LH_CTOR_DATA; LH_NOMINAL]; ASM_MESON_TAC[LH_CTOR_DATA; LH_NOMINAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`g:lh_entry list`;`a:lh_term`;`a:lh_term`;`carrier:lh_term`] LH_RELATIVE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_HAS];
    DISCH_THEN(MP_TAC o SPEC `d:num->A` o GEN_REWRITE_RULE I [LH_HOLDS]) THEN
    ASM_REWRITE_TAC[LH_SAT; LH_CALL; APPEND; LH_APPS; LH_EVAL]]);;
