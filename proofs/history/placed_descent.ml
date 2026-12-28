(* The observer conditions to supply on the earlier expanded signature
   before the placement is chosen. The dispatch law is pointwise in
   the permitted cuts. It has no access to a desired earlier port. *)
let LH_EARLIER_OBSERVER = new_definition
 `lh_earlier_observer (k:num->A->bool) w e m r cap N J G fs ps base g <=>
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k exp w /\ ~lh_named exp g /\
    (!j. j < LENGTH fs ==> G (lh_global (lh_name (EL j fs)) (list_of_seq r m)) = {}) /\
    (!j ns. ~(j = g) /\ ~MEM j (MAP lh_name fs) ==> lh_pure (G (lh_global j ns))) /\
    (!bs. lh_pure (G (lh_bytes bs))) /\
    (!ctx d h. lh_paint_frame k w r N ps base ctx d h
       ==> lh_watch k w exp m r cap ctx N J G d h) /\
    (!P. lh_inert_cuts e P /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) [])
         ==> lh_dispatch_steps k w exp m r cap N J G ps base P g)`;;

let LH_DESCENT_READY = prove
 (`!k:num->A->bool w e m r cap N J G fs ps base g P W B tag count.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared e /\ lh_indexed e /\ lh_fresh e (lh_names fs) /\
    lh_earlier_observer k w e m r cap N J G fs ps base g /\
    lh_cut_addresses P m fs ps W B /\
    (!p. P p ==> lh_eval k w r base p = w (lh_global g []) [] /\
           ((?j more. p = lh_apps (lh_var j) more) \/
            (?c ls' more. p = lh_call c ls' more /\ MEM c (MAP lh_name fs)))) /\
    (!j. j < LENGTH fs /\ W j = B ==> count = LENGTH (lh_indices (EL j fs))) /\
    G (lh_global g []) = lh_marker k N tag [] (w (lh_global g []) []) count
    ==> lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count`,
  REWRITE_TAC[LH_EARLIER_OBSERVER; LH_DESCENT_DATA; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TEMPORARY_STEPS) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[]; FIRST_ASSUM MATCH_MP_TAC THEN
      CONJ_TAC THENL [MATCH_MP_TAC LH_TEMPORARY_CUTS THEN EXISTS_TAC `fs:lh_family list`;
                     ALL_TAC] THEN ASM_MESON_TAC[]];
    ASM_MESON_TAC[]]);;

let LH_PLACED_DESCENT = prove
 (`!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits nr names B n t g N J G K H h tag count.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps in
    let D = lh_scan_domain e old (ls,l) q hits m (lh_vocab sigs) r0 in
    let A = lh_target_at now later params ren visits s rho B in
    let U = lh_scanned_term e old (ls,l) q in
    let marked = lh_paired_terms e old (ls,l) q now later params ren visits s rho B g n t in
    let exp = APPEND e (lh_permit r0 (lh_headers m wide)) in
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
    (!i. i < l ==> x i = lh_eval k v r d (s i) /\ h i = lh_notes k v r N K H d (\j. {}) (s i)) /\
    lh_indexed e /\ lh_earlier_observer k w e m r0 cap N J G wide ps x g /\
    (!i. i < LENGTH wide /\ W i = B ==> count = LENGTH (lh_indices (EL i wide)))
    ==> ?S. FINITE S /\ S SUBSET lh_located_sites D A U /\
        lh_descent_data k w exp m r0 cap N J G wide ps x S g W B tag count /\
        lh_painted S g n (U n t) marked /\
        (!fields inputs cs b is.
          lh_follow k (lh_notes k v r N K H (lh_before_field d fields n) (\j. {}) target) inputs cs b is
          ==> lh_follow k (lh_notes k w r0 N J G (lh_before_field x fields n)
                (ITER n (lh_push {}) h) marked) inputs cs b is)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_PAINTED_START)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `S:lh_term->bool` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))] THEN
  EXISTS_TAC `S:lh_term->bool` THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_DESCENT_READY) THEN BETA_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
      ASM_MESON_TAC[LH_CHECK_FAMILIES];
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SCAN_OBSERVERS]) THEN
      FIRST_ASSUM ACCEPT_TAC]);;
