(* Restrict the needed role equations directly. A future role may be
   absent at the earlier scope. No rule for absent roles is required. *)
let LH_ISSUED_Q_AT = prove
 (`!k:num->A->bool w e N J d tag D G old.
    lh_issued_notes k w e N J d tag D G /\ lh_includes old e
    ==> lh_q_entries old N G tag`,
  REWRITE_TAC[LH_ISSUED_NOTES; LH_Q_ENTRIES; LH_PRESENT; ALL; LH_INCLUDES] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1 o CONJUNCT2) ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`lh_roleof op (lh_id_of old op)`;
      `lh_id_of old op`; `ns:num list`]) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl))) THEN
  ASM_SIMP_TAC[LH_ENTRY_NAMES; LH_ITEM_INSTRUCTION; MEM; distinctness "lh_role"]);;

let LH_OVERLAY_Q = prove
 (`!old e wide P:lh_symbol->A lh_note->bool N c ns note j.
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_prepared old /\ lh_fresh old (lh_names wide) /\ ~lh_named old c /\
    lh_static old e /\ lh_same_keys old e /\ lh_q_entries old N P j
    ==> lh_q_entries e N G j`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_STATIC_ROLES) THEN
  MP_TAC(INST [`old:lh_item list`,`e:lh_item list`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OVERLAY_PUBLIC))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_Q_ENTRIES] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `lh_named old (lh_id_of old op)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PRESENT; ALL; LH_PREPARED; LH_BOUND_NAMES; LH_NAMED];
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[LH_Q_ENTRIES; LH_SAME_KEYS]]);;

let LH_SCOPE_PRIMITIVES = prove
 (`!k:num->A->bool y w old m r cap wide.
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    lh_prepared old /\ lh_fresh old (lh_names wide) /\ lh_prior_uses k y old /\
    lh_agrees (lh_vocab old) y w /\ lh_live k e w
    ==> lh_primitives_ready k w e m r cap /\ lh_q_domains k w e m r cap`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`m:num`;`r:num->num`;`cap:num`] o
    GEN_REWRITE_RULE I [LH_PRIOR_USES]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `w:lh_symbol->A list->A`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREPARED]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_REGISTER] o
    CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREPARED] o CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE]) THEN
  MP_TAC(SPEC_ALL LH_HEADER_STATIC) THEN ASM_REWRITE_TAC[LH_STATIC] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LH_OLD_PRIMITIVES THEN MAP_EVERY EXISTS_TAC [`y:lh_symbol->A list->A`;`old:lh_item list`];
    MATCH_MP_TAC LH_OLD_QUOT THEN EXISTS_TAC `old:lh_item list`] THEN
  ASM_SIMP_TAC[LH_HEADER_PERSISTENCE]);;

let LH_SCOPE_QUOTIENTS = prove
 (`!k:num->A->bool v public N J u j D P y w old m r cap wide c ns note.
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let G = lh_overlay P wide (lh_global c ns) note in
    oc_sizes k /\ (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    lh_issued_notes k v public N J u j D P /\ lh_includes old public /\
    lh_prepared old /\ lh_fresh old (lh_names wide) /\ ~lh_named old c /\
    lh_prior_uses k y old /\ lh_agrees (lh_vocab old) y w /\ lh_live k e w
    ==> lh_primitives_ready k w e m r cap /\ lh_q_entries e N G j /\
        (!ctx d. lh_fits k w r ctx d ==> lh_quot_observers k w e m r cap ctx N G d)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SCOPE_PRIMITIVES)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(INST [`APPEND old (lh_permit r (lh_headers m wide))`,`e:lh_item list`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OVERLAY_Q))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LH_HEADER_STATIC; LH_HEADER_PERSISTENCE] THEN ASM_MESON_TAC[LH_ISSUED_Q_AT];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_Q_BANK_OBSERVERS THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_LIVE; LH_PREPARED; LH_REGISTER]);;
