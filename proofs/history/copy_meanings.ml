let LH_MAP_PAIR_LEFT = prove
 (`!xs:A list ys:B list p f:A->C.
    ALL2 p (MAP f xs) ys <=> ALL2 (\x y. p (f x) y) xs ys`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL2; MAP]);;

let LH_SPECIAL_CTORS = prove
 (`!ps us qs f g e s p q ren.
    lh_expand_fam e s p q ren (lh_special ps us qs f) g ==>
    ALL2 (\a b. lh_expand_ctor e s p q ren (lh_special_ctor ps us qs a) b)
         (lh_ctors f) (lh_ctors g)`,
  REWRITE_TAC[LH_SPECIAL; LH_EXPAND_FAM; LH_MAP_PAIR_LEFT] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_CTORS]);;

let LH_COPY_MEANINGS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_block_sources e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ i < LENGTH wide /\ LENGTH fs <= i
    ==> let a = EL i vs in
        lh_ctor_meanings k u (lh_leval r o lh_actuals (lh_levels a))
          (lh_eval k u r d o lh_feed lh_var (lh_fixed_args a)) (lh_owner a) =
        lh_ctor_meanings k u r d (EL i wide)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  MP_TAC(ISPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `lh_pars (HD fs)`;`lh_height (HD fs)`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`i:num`] LH_COPY_MATCH) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_CHECK_FAMILIES]; ALL_TAC] THEN
  REWRITE_TAC[LH_ADDRESS; PAIR_EQ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_CTOR_MEANINGS] THEN MATCH_MP_TAC LH_PAIRED_MAP THEN
  FIRST_ASSUM(fun th -> let pair = MATCH_MP LH_SPECIAL_CTORS th in
    EXISTS_TAC (rand(rator(rator(concl pair)))) THEN CONJ_TAC THENL [ACCEPT_TAC pair; ALL_TAC]) THEN
  MAP_EVERY X_GEN_TAC [`a:lh_ctor`;`b:lh_ctor`] THEN BETA_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_PARALLEL_MEANING THEN
  MP_TAC(ISPECL ([`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] @ [`gs:lh_family list`;`us:lh_level list`;`qs:lh_term list`;
    `f:lh_family`;`a:lh_ctor`;`EL i (wide:lh_family list)`;`b:lh_ctor`]) LH_SPECIALIZED_PARALLEL) THEN
  ASM_SIMP_TAC[LET_DEF; LET_END_DEF; MEM_EL] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC LH_EARLIER_BINDERS THEN ASM_MESON_TAC[]);;
