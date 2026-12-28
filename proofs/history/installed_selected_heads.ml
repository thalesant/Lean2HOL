let LH_SELECTED_MASK = prove
 (`!k:num->A->bool v e m r cap fs ps N J G label i.
    lh_selected_scope k v e m r cap fs ps N J G label i
    ==> !x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7`,
  REWRITE_TAC[LH_SELECTED_SCOPE] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPECL [`[]:lh_entry list`;`\j:num. lh_star (k:num->A->bool)`] o CONJUNCT2) THEN
  REWRITE_TAC[LH_BINDERS; ALL; LH_FITS_EMPTY] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[LH_WATCH] THEN MESON_TAC[]);;

let LH_INSTALLED_SELECTED_HEADS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d N J G label i l limit.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let v = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ i < LENGTH wide /\ ~(i < LENGTH fs) /\
    lh_selected_scope k v exp m r cap wide ps N J G label i
    ==> lh_selected_heads k v r N J G (lh_formals m,LENGTH ps) q hits d
          (lh_catalogue_prefix e wide vs i) (label i) (LENGTH (lh_indices (EL i wide)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let use th = MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] in
  use LH_HIT_SELECTED THEN use LH_COMPARISON_INPUTS THEN use LH_COMPARISON_LIVE THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_BLOCK_CONTEXT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_SELECTED_MASK) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ABBREV_TAC `v = lh_comparison_table (k:num->A->bool) w e m r cap fs wide (lh_pars (HD fs))
    (lh_height (HD fs)) vs ks q` THEN
  let ps = `lh_pars (HD fs)` in
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`r:num->num`;`N:A->bool`;
    `J:num->num`;`G:lh_symbol->A lh_note->bool`;`m:num`;`cap:num`;`wide:lh_family list`;ps;
    `APPEND e (lh_permit r (lh_headers m wide))`;`q:lh_instance->num->num`;`hits:lh_hit list`;
    `d:num->A`;`lh_catalogue_prefix e wide vs i`;`label:num->num`;`i:num`] LH_SELECTED_HITS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;ps;`lh_height (HD fs)`;
    `i:num`;`xs:A list`;`d:num->A`;`N:A->bool`] LH_HEADER_PARAMETER_CLEAR) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC LH_WALK_AGREE THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`cap:num`;`[]:lh_entry list`] THEN
  REWRITE_TAC[APPEND] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE]));;
