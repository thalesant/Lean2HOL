let LH_OWNER_MEANINGS = new_definition
 `lh_owner_meanings (k:num->A->bool) u r d a =
    lh_ctor_meanings k u (lh_leval r o lh_actuals (lh_levels a))
       (lh_eval k u r d o lh_feed lh_var (lh_fixed_args a)) (lh_owner a)`;;

let LH_TRANSFER_COPIES = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs and pub = lh_public_code k u r d vs in
    let args = \i. MAP (lh_eval k v r d) (lh_fixed_args (EL i vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_block_sources e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ 0 < l /\
    (!z. D z /\ LENGTH fs <= FST z ==>
         ?a. lh_local_laws k l (b (FST z)) (args (FST z)) (SND z)
           (lh_owner_meanings k u r d (EL (FST z) vs)) (pub z) a)
    ==> ?t. (!z. D z /\ LENGTH fs <= FST z ==>
         lh_track k l (b (FST z)) (lh_original_desc k l b args z) (\n. t n z) (pub z) /\
         lh_written_steps k u r d wide l b t z /\
         lh_written_cases k u r d wide vs b pub t z)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_WIDE_ORDER) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  ABBREV_TAC `l = lh_leval r h` THEN
  ABBREV_TAC `b = lh_original_label (k:num->A->bool) l r vs` THEN
  ABBREV_TAC `pub = lh_public_code (k:num->A->bool) u r d vs` THEN
  ABBREV_TAC `args = \i. MAP (lh_eval (k:num->A->bool) v r d) (lh_fixed_args (EL i vs))` THEN
  EXISTS_TAC `\n z. (@a. lh_local_laws (k:num->A->bool) l (b (FST z)) (args (FST z)) (SND z)
           (lh_owner_meanings k u r d (EL (FST z) vs)) (pub z) a) n` THEN
  BETA_TAC THEN X_GEN_TAC `z:num#A list` THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST (z:num#A list) < LENGTH (wide:lh_family list)`
    ASSUME_TAC THENL [ASM_MESON_TAC[LH_INDEX_DOMAIN]; ALL_TAC] THEN
  MP_TAC(ISPECL ([`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] @ [`FST (z:num#A list)`]) LH_COPY_MEANINGS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[GSYM LH_OWNER_MEANINGS] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`u:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `wide:lh_family list`;`vs:lh_view list`;`l:num`;`b:num->A`;`args:num->A list`;
    `z:num#A list`;`pub:num#A list->A`;
    `\n z. (@a. lh_local_laws (k:num->A->bool) l (b (FST z)) (args (FST z)) (SND z)
           (lh_owner_meanings k u r d (EL (FST z) vs)) (pub z) a) n`] LH_LOCAL_LAWS_EQ) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN(fun th -> MATCH_MP_TAC(fst(EQ_IMP_RULE th))) THEN
  MATCH_MP_TAC SELECT_AX THEN ASM_MESON_TAC[]);;
