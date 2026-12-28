let LH_OBSERVED_ORIGIN = prove
 (`!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits nr names B n t g N J G K H tag count
       zs fields y coords rows owner result witness inputs cs is.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps in
    let D = lh_scan_domain e old (ls,l) q hits m (lh_vocab sigs) r0 in
    let U = lh_scanned_term e old (ls,l) q in
    let W = \i. lh_sub s (lh_inst rho (lh_catalogue_call vs i)) in
    let target = lh_after_scan now later params ren s rho n t in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < l /\
    lh_scan_observers k w v r0 r N J G K H x d s rho B g tag count
      e old (ls,l) q hits now later params ren visits m (lh_vocab sigs) names /\
    D n t /\ lh_visits_in now later params ren visits n (lh_special_term s rho n t) /\
    (!i. i < l ==> x i = lh_eval k v r d (s i) /\ lh_pure (lh_notes k v r N K H d (\j. {}) (s i))) /\
    lh_indexed e /\ lh_earlier_observer k w e m r0 cap N J G wide ps x g /\
    (!i. i < LENGTH wide /\ W i = B ==> count = LENGTH (lh_indices (EL i wide))) /\
    lh_return_row k w e m r0 cap wide ps x zs fields y coords rows owner result witness /\
    n < LENGTH zs /\ EL n zs = lh_assume (U n t) /\
    lh_follow k (lh_notes k v r N K H (lh_before_field d fields n) (\j. {}) target)
      inputs cs tag is
    ==> ?i. B = W i /\ i < LENGTH wide /\
         (i,is) IN lh_prior_inputs (lh_truth_rules k (lh_eval k y r0) x coords rows owner result) witness`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let ps = `lh_pars (HD fs)`
  and h = `lh_parameter_notes (k:num->A->bool) v r N K H d s (LENGTH (lh_pars (HD fs)))` in
  MP_TAC(INST [ps,`ps:lh_entry list`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PARAMETER_FRAME))) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RETURN_ROW]) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(INST [h,`h:num->A lh_note->bool`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PLACED_DESCENT))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `S:lh_term->bool` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))] THEN
  let source = `lh_scanned_term e (MAP lh_name fs) (lh_formals m,LENGTH (lh_pars (HD fs))) q n t`
  and painted = `lh_paired_terms e (MAP lh_name fs) (lh_formals m,LENGTH (lh_pars (HD fs))) q
      (lh_record_run [] (APPEND xs ys)) later params ren visits s rho B g n t` in
  MP_TAC(INST [ps,`ps:lh_entry list`;h,`h:num->A lh_note->bool`;
      `r0:num->num`,`r:num->num`;`wide:lh_family list`,`fs:lh_family list`;
      `S:lh_term->bool`,`P:lh_term->bool`;source,`f:lh_term`;painted,`marked:lh_term`;
      `\i. lh_inst rho (lh_catalogue_call vs i)`,`W:num->lh_term`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RETURN_INPUT))) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[]]);;
