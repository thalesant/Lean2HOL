(* A real key always has a nonempty fixed prefix. K.52 alone does
   not imply this fact. Use the failed absence test in the scan. *)
let LH_VISIT_NONEMPTY = prove
 (`!e s p q d f us xs ys t.
    MEM t (FST (lh_visit e s p q d f us xs ys))
    ==> !gs vs qs. lh_hit_key t = lh_nested gs vs qs ==> ~(qs = [])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[MEM; FST] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LH_HIT_KEY; injectivity "lh_instance"] THEN
  ASM_MESON_TAC[MAP_EQ_NIL; ALL]);;

let LH_WALK_NONEMPTY = prove
 (`!a e s p q d xs ys t.
    MEM t (FST (lh_walk e s p q d xs ys a))
    ==> !gs vs qs. lh_hit_key t = lh_nested gs vs qs ==> ~(qs = [])`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_WALK; LH_PAIR_WALK; LET_DEF; LET_END_DEF; FST; MEM_APPEND; MEM] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_VISIT_NONEMPTY]);;

let LH_KEY_NONEMPTY = prove
 (`!e s p q fs ps keys hits gs us qs.
    lh_discovery e s p q fs ps keys hits /\ MEM (lh_nested gs us qs) keys
    ==> ~(qs = [])`,
  REWRITE_TAC[LH_DISCOVERY; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun pair -> let th = CONJUNCT1 pair in
    MP_TAC(CONJUNCT2 pair) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th)); LH_FIRSTS_MEM; MEM_MAP] THEN
    REWRITE_TAC[CONJUNCT1 th; LH_SCAN; LH_MEM_FLAT]) THEN
  MESON_TAC[LH_WALK_NONEMPTY]);;

let LH_REAL_PREFIX = prove
 (`!e m r bound gs keys hits wide vs packs out q roots bundles i.
    lh_install e m r bound gs keys hits wide vs packs out /\
    lh_renaming e m gs (lh_pars (HD gs)) keys hits wide q roots bundles /\
    i < LENGTH wide /\ LENGTH gs <= i
    ==> ~(lh_fixed_args (EL i vs) = []) /\
        ?fs. MEM (lh_nested fs (lh_levels (EL i vs)) (lh_fixed_args (EL i vs))) keys /\
             MEM (lh_owner (EL i vs)) fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`bound:num`;`gs:lh_family list`;
    `lh_pars (HD gs)`;`lh_height (HD gs)`;`keys:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`i:num`] LH_COPY_MATCH) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_CHECK_FAMILIES]; ALL_TAC] THEN
  REWRITE_TAC[LH_ADDRESS; PAIR_EQ] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_RENAMING]) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ASM_MESON_TAC[LH_KEY_NONEMPTY]);;
