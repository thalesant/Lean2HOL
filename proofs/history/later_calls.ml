let LH_LATER_AT = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i js y.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs and pub = lh_public_code k u r d vs in
    let args = \i. MAP (lh_eval k v r d) (lh_fixed_args (EL i vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    i < LENGTH fs /\ lh_index_domain k w r d fs (i,js) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
    ==> D (i,js) /\ b i = lh_family k (lh_name (EL i fs)) (list_of_seq r m) 0 l /\
        args i = xs /\
        pub (i,js) = lh_run_args k (y (lh_global (lh_name (EL i fs)) (list_of_seq r m)) []) (APPEND xs js)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] LH_ROOT_LIVE) THEN
  MP_TAC(ISPECL params LH_PUBLIC_AT) THEN
  MP_TAC(ISPECL (params @ [`i:num`;`js:A list`]) LH_COMPARISON_ROOT) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
    STRIP_ASSUME_TAC(MATCH_MP LH_ROOT_FRONT (CONJ a b)))) THEN
  SUBGOAL_THEN `lh_index_domain (k:num->A->bool) w r d wide (i,js)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LH_INDEX_DOMAIN] THEN ASM_MESON_TAC[LH_INDEX_DOMAIN; FST; SND]; ALL_TAC] THEN
  FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
    STRIP_ASSUME_TAC(MATCH_MP LH_ROOT_VIEW (CONJ a b)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_ORIGINAL_VIEW]) THEN
  ASM_REWRITE_TAC[LH_ORIGINAL_LABEL; LH_OWNER; LH_LEVELS; LH_FIXED_ARGS; LH_FORMAL_KEY] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[LH_PARAMS_AGREE; LH_LIVE; LH_BLOCK_CONTEXT]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:lh_symbol->A list->A) (lh_global (lh_name (EL i fs)) (list_of_seq r m)) =
      v (lh_global (lh_name (EL i fs)) (list_of_seq r m))` SUBST1_TAC THENL
   [ASM_MESON_TAC[LH_AGREES_AT; LH_ROOT_KEY]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `lh_descriptor_code (k:num->A->bool) w v e m r cap wide ps h vs d (i,js)` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC LH_DESCRIPTOR_ROOT THEN ASM_MESON_TAC[]);;
