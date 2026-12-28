let LH_BLOCK_CONTEXT = prove
 (`!e m r cap fs ks hits wide vs packs out.
    lh_install e m r cap fs ks hits wide vs packs out ==>
    lh_derives e m r cap (lh_ctx (lh_pars (HD fs)))`,
  REWRITE_TAC[LH_INSTALL; LET_DEF; LET_END_DEF; LH_CHECK_FAMILIES; GSYM ALL_MEM;
    LH_HEADER_OK] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (HD fs) (fs:lh_family list)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `fs:lh_family list` list_CASES) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[HD; MEM];
    ASM_MESON_TAC[LH_CTX_INIT]]);;

let LH_BLOCK_PARAMETERS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out xs d.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_walk_fields k w r (\j. lh_star k) (lh_pars (HD fs)) xs d
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let v = lh_expanded_table k w e m r cap wide ps h vs in
        let f = lh_expanded_code k w e m r cap wide ps h vs in
        lh_realization k v e m r cap /\
        lh_realization k v (APPEND e (lh_permit r (lh_headers m wide))) m r cap /\
        lh_fits k v r ps d /\ lh_completes k v r m wide ps d (f d) /\
        (!q. f d q IN lh_class k (lh_leval r h))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`]
    LH_EXPANDED_LIVE) THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `v = lh_expanded_table (k:num->A->bool) w e m r cap wide (lh_pars (HD fs))
                                    (lh_height (HD fs)) vs` THEN
  SUBGOAL_THEN `lh_fits (k:num->A->bool) v r (lh_pars (HD fs)) d /\
       MAP (lh_eval k v r d) (lh_vars (LENGTH (lh_pars (HD fs))) 0) = xs`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC LH_PARAMS_AGREE THEN
    MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`cap:num`] THEN
    ASM_MESON_TAC[LH_BLOCK_CONTEXT; LH_LIVE]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_fits (k:num->A->bool) w r (lh_pars (HD fs)) d` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`lh_pars (HD fs)`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
      `[]:lh_entry list`;`\j:num. lh_star (k:num->A->bool)`;`xs:A list`;`d:num->A`] LH_WALK_FITS) THEN
    ASM_REWRITE_TAC[APPEND; LH_FITS_EMPTY]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_LIVE_AGREE; LH_LIVE];
    ASM_MESON_TAC[LH_LIVE];
    ASM_REWRITE_TAC[LH_COMPLETES] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `lh_index_domain (k:num->A->bool) w r d wide (i,ys)` ASSUME_TAC THENL
     [MATCH_MP_TAC LH_INDEX_RETURN THEN
      MAP_EVERY EXISTS_TAC [`e:lh_item list`;`v:lh_symbol->A list->A`;`m:num`;`cap:num`;
         `lh_pars (HD fs)`;`lh_height (HD fs)`] THEN ASM_MESON_TAC[LH_LIVE];
      ASM_MESON_TAC[LH_INDEX_DOMAIN; FST]];
    GEN_TAC THEN MATCH_MP_TAC LH_EXPANDED_CLASS THEN ASM_MESON_TAC[LH_WIDE_ORDER; LH_LIVE]]);;
