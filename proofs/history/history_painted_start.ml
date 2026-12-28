(* Choose one placement and one finite policy before varying fields or
   reading any later sample. Keep the selected syntax B throughout. *)
let LH_HISTORY_PAINTED_START = prove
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
    (!i. i < l ==> x i = lh_eval k v r d (s i) /\ h i = lh_notes k v r N K H d (\j. {}) (s i))
    ==> ?S. FINITE S /\ S SUBSET lh_located_sites D A U /\ lh_painted S g n (U n t) marked /\
        lh_cut_addresses S m wide ps (\i. lh_sub s (lh_inst rho (lh_catalogue_call vs i))) B /\
        (!p. S p ==> lh_eval k w r0 x p = w (lh_global g []) [] /\
           ((?j more. p = lh_apps (lh_var j) more) \/
            (?c ls' more. p = lh_call c ls' more /\ MEM c (MAP lh_name wide)))) /\
        (!fields inputs cs b is.
          lh_follow k (lh_notes k v r N K H (lh_before_field d fields n) (\j. {}) target) inputs cs b is
          ==> lh_follow k (lh_notes k w r0 N J G (lh_before_field x fields n)
                (ITER n (lh_push {}) h) marked) inputs cs b is)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SCAN_OBSERVERS]) THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF; GSYM LH_PAIRED_TERMS] LH_PAIRED_SCAN)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `S:lh_term->bool` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))] THEN
  EXISTS_TAC `S:lh_term->bool` THEN
  REPEAT (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(S:lh_term->bool) p`) o SPEC `p:lh_term`) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
      `r0:num->num`;`r:num->num`;`N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;
      `K:num->num`;`H:lh_symbol->A lh_note->bool`;`x:num->A`;`d:num->A`;`s:num->lh_term`;
      `rho:num->lh_level`;`B:lh_term`;`g:num`;`tag:num`;`count:num`;`e:lh_item list`;
      `MAP lh_name fs`;`lh_formals m,LENGTH (lh_pars (HD fs))`;`q:lh_instance->num->num`;
      `hits:lh_hit list`;`lh_record_run [] (APPEND xs ys)`;`later:num list`;`params:lh_level list#num`;
      `ren:lh_instance->num->num`;`visits:lh_hit list`;`m:num`;
      `lh_vocab (APPEND e (lh_permit r0 (lh_headers m fs)))`;`names:num list`;
      `xs:(lh_tx#lh_item list#(lh_item list)list)list`;
      `ys:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`n:num`;`t:lh_term`;
      `h:num->A lh_note->bool`;`fields:A list`] LH_FIELD_START) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[LH_VISIBLE_AT; SND] THEN REPEAT CONJ_TAC THEN TRY REFL_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]]);;
