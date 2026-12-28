(* The two lists here are the ones in the expanded signatures. Keep
   both complete scan certificates at the same field offset. *)
let LH_TWIN_FIELDS = new_definition
 `lh_twin_fields e0 old p0 q0 hits0 levels keys r0 e later p q hits s rho zs ds <=>
    !n. n < LENGTH ds ==> n < LENGTH zs /\
      ?t. lh_scan_domain e0 old p0 q0 hits0 levels keys r0 n t /\
          lh_visits_in e later p q hits n (lh_special_term s rho n t) /\
          EL n zs = lh_assume (lh_scanned_term e0 old p0 q0 n t) /\
          EL n ds = lh_assume (lh_after_scan e later p q s rho n t)`;;

let LH_HISTORY_TWINS = prove
 (`!l0 limit0 l limit e0 us r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 q0 roots0 bundles0
     e m r cap fs ks hits wide vs packs out q roots bundles qs i z b z' j.
    let ps = lh_pars (HD fs) and ps0 = lh_pars (HD fs0) in
    let p = (lh_formals m,LENGTH ps) and p0 = (lh_formals (LENGTH us),LENGTH ps0) in
    let s = MAP lh_name fs and s0 = MAP lh_name fs0 in
    let a = lh_row_ctor vs z' and a0 = lh_row_ctor vs0 z in
    let c = EL j (lh_ctors (EL b wide)) and c0 = EL j (lh_ctors (EL i wide0)) in
    let sigs0 = APPEND e0 (lh_permit r0 (lh_headers (LENGTH us) fs0)) in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_program lh_catalog limit0 [] l0 /\ e0 = lh_record_run [] l0 /\ lh_prepared sigs0 /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\ lh_prepared sigs /\
    lh_install e0 (LENGTH us) r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 /\
    lh_renaming e0 (LENGTH us) fs0 ps0 ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_row_at vs0 i z j /\ lh_row_at vs b z' j /\ a = lh_special_ctor ps us qs a0
    ==> lh_twin_fields e0 s0 p0 q0 hits0 (LENGTH us) (lh_vocab sigs0) r0
          e s p q hits (lh_feed lh_var qs) (lh_actuals us)
          (lh_fields c0) (lh_fields c)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_TWIN_FIELDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_PAIRED_FIELDS)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; EXISTS_TAC `t:lh_term`] THEN
  REWRITE_TAC[LH_SCAN_DOMAIN; LH_VISITS_IN; LH_AFTER_SCAN; LH_SCANNED_TERM; LH_SPECIAL_TERM; SND] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let LH_TWIN_ORIGIN = prove
 (`!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits nr names B n f g N J G K H tag count
       zs fields y coords rows owner result witness inputs cs is ds.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps in
    let W = \i. lh_sub s (lh_inst rho (lh_catalogue_call vs i)) in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < l /\
    lh_scan_observers k w v r0 r N J G K H x d s rho B g tag count
      e old (ls,l) q hits now later params ren visits m (lh_vocab sigs) names /\
    (!i. i < l ==> x i = lh_eval k v r d (s i) /\ lh_pure (lh_notes k v r N K H d (\j. {}) (s i))) /\
    lh_indexed e /\ lh_earlier_observer k w e m r0 cap N J G wide ps x g /\
    (!i. i < LENGTH wide /\ W i = B ==> count = LENGTH (lh_indices (EL i wide))) /\
    lh_return_row k w e m r0 cap wide ps x zs fields y coords rows owner result witness /\
    lh_twin_fields e old (ls,l) q hits m (lh_vocab sigs) r0 now later params ren visits s rho zs ds /\
    n < LENGTH ds /\ EL n ds = lh_assume f /\
    lh_follow k (lh_notes k v r N K H (lh_before_field d fields n) (\j. {}) f)
      inputs cs tag is
    ==> ?i. B = W i /\ i < LENGTH wide /\
         (i,is) IN lh_prior_inputs (lh_truth_rules k (lh_eval k y r0) x coords rows owner result) witness`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_TWIN_FIELDS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `n < LENGTH (ds:lh_entry list)`) o SPEC `n:num`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t:lh_term`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OBSERVED_ORIGIN)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    SUBGOAL_THEN `lh_after_scan (lh_record_run [] (APPEND xs ys)) later params ren s rho n t = f`
       SUBST1_TAC THENL [ASM_MESON_TAC[LH_ENTRY_INJ]; FIRST_ASSUM ACCEPT_TAC]; REWRITE_TAC[]]);;
