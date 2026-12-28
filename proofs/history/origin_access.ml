let LH_ORIGIN_ACCESS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d
    ==> lh_prepared e /\ lh_prepared (APPEND e (lh_permit r (lh_headers m fs))) /\
        lh_prepared (APPEND e (lh_permit r (lh_headers m wide))) /\
        lh_agrees (lh_vocab e) w u`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let use th = MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] in
  use LH_ROOT_LIVE THEN use LH_COMPARISON_LIVE THEN use LH_COMPARISON_INPUTS THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [LH_LIVE] th))));;

let LH_ORIGIN_BLOCK = prove
 (`!e m r cap fs ks hits wide vs packs out q roots bundles gs us qs
       k:num->A->bool y r0 v d x.
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    MEM (lh_nested gs us qs) ks /\
    lh_walk_fields k y r0 (\j. lh_star k) (lh_pars (HD gs)) (MAP (lh_eval k v r d) qs) x
    ==> 0 < LENGTH (lh_pars (HD gs)) /\ ?nr. MEM (lh_block (LENGTH us) gs nr) e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP LH_WALK_STACK) THEN
    REWRITE_TAC[LENGTH_MAP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`; LENGTH_EQ_NIL] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING]) THEN ASM_MESON_TAC[LH_KEY_NONEMPTY];
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [REWRITE_RULE[LET_DEF; LET_END_DEF; GSYM ALL_MEM] LH_EXPANSION]) THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `MEM (lh_nested gs us qs) ks`) o
      SPEC `lh_nested gs us qs`) THEN
    REWRITE_TAC[LH_COPY_GUARDS; LH_ARGUMENTS] THEN MESON_TAC[]]);;
