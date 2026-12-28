let LH_ROOT_MATCH = prove
 (`!e m fs ps ks hits wide q roots bundles i.
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_fresh e (lh_names wide) /\ i < LENGTH fs ==>
    lh_expand_fam e (MAP lh_name fs) (lh_formals m,LENGTH ps) q I (EL i fs) (EL i wide)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
    STRIP_ASSUME_TAC(MATCH_MP LH_ROOT_FRONT (CONJ a b)))) THEN
  FIRST_ASSUM(fun a -> let pairs = el 1 (CONJUNCTS
    (GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING] a)) in
    FIRST_ASSUM(fun b -> STRIP_ASSUME_TAC (MATCH_MP LH_PAIR_LEFT (CONJ pairs
      (MATCH_MP MEM_EL b))))) THEN
  SUBGOAL_THEN `MEM y (wide:lh_family list)` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING]) THEN
    ASM_REWRITE_TAC[MEM_APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_name y = lh_name (EL i wide)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_EXPAND_FRONT) THEN
    ASM_REWRITE_TAC[LH_FRONT; PAIR_EQ; I_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[LH_FAMILY_BY_NAME; MEM_EL]);;

let LH_EXPANDED_CTORS = prove
 (`!f e s p q ren g. lh_expand_fam e s p q ren f g ==>
    ALL2 (lh_expand_ctor e s p q ren) (lh_ctors f) (lh_ctors g)`,
  MATCH_MP_TAC LH_FAM_INDUCT THEN REWRITE_TAC[LH_EXPAND_FAM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_CTORS]);;

let LH_ROOT_MEANINGS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ i < LENGTH fs
    ==> lh_ctor_meanings k u r d (EL i fs) = lh_ctor_meanings k u r d (EL i wide)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
    STRIP_ASSUME_TAC(MATCH_MP LH_ROOT_FRONT (CONJ a b)))) THEN
  REWRITE_TAC[LH_CTOR_MEANINGS] THEN MATCH_MP_TAC LH_PAIRED_MAP THEN
  EXISTS_TAC `lh_expand_ctor e (MAP lh_name fs) (lh_formals m,LENGTH (lh_pars (HD fs))) q I` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LH_EXPANDED_CTORS THEN MATCH_MP_TAC LH_ROOT_MATCH THEN
    ASM_MESON_TAC[LH_CHECK_FAMILIES]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:lh_ctor`;`b:lh_ctor`] THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_PARALLEL_MEANING THEN
  MP_TAC(ISPECL ([`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] @ [`EL i (fs:lh_family list)`;`a:lh_ctor`;
    `EL i (wide:lh_family list)`;`b:lh_ctor`]) LH_ROOT_FIELDS) THEN
  ASM_SIMP_TAC[LET_DEF; LET_END_DEF; MEM_EL]);;
