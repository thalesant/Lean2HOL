let LH_COMPARISON_ACCESS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles
    ==> lh_fresh e (lh_names wide) /\ lh_agrees (lh_vocab e) w u /\
        lh_live k (APPEND e (lh_permit r (lh_headers m wide))) u`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_COMPARISON_LIVE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ROOT_LIVE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_INSTALL]) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; LH_CHECK_FAMILIES] THEN MESON_TAC[];
    MATCH_MP_TAC LH_AGREES_TRANS THEN
    EXISTS_TAC `lh_root_table (k:num->A->bool) w e m r cap fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_AGREES; LH_VOCAB_APPEND; SUBSET]]);;

let LH_GHOST_ACCESS = prove
 (`!k:num->A->bool y u old m r wide a.
    let exp = APPEND old (lh_permit r (lh_headers m wide)) in
    let g = lh_spare exp in
    let z = lh_ghost_value u g a in
    lh_agrees (lh_vocab old) y u /\ lh_live k exp u
    ==> ~lh_named exp g /\ ~lh_named old g /\ lh_agrees (lh_vocab old) y z /\ lh_live k exp z`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`u:lh_symbol->A list->A`;`APPEND old (lh_permit r (lh_headers m wide))`;`a:A`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_GHOST_EXTENSION)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_LIVE]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[LH_NAMED; MEM_APPEND];
    ASM_MESON_TAC[LH_AGREES; LH_VOCAB_APPEND; SUBSET];
    ASM_MESON_TAC[LH_LIVE_AGREE]]);;
