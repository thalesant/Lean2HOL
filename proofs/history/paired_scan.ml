let LH_PAIRED_SCAN = prove
 (`!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits nr names B n t g.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps in
    let D = lh_scan_domain e old (ls,l) q hits m (lh_vocab sigs) r0 in
    let A = lh_target_at now later params ren visits s rho B in
    let U = lh_scanned_term e old (ls,l) q in
    let C = \j a. (?T'. lh_appears now later params ren j (lh_special_term s rho j a) T') \/
                     (?T'. lh_appears e old (ls,l) q j a T') in
    let u = lh_paint_scan A C U g n t in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < l /\ ~lh_from_args names s B /\
    lh_agrees (lh_vocab sigs) w v /\ ALL (lh_hit_value k w r0 x (ls,l) q) hits /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    (!i. i < l ==> lh_eval k v r d (s i) = x i) /\ D n t
    ==> ?S. FINITE S /\ S SUBSET lh_located_sites D A U /\ lh_painted S g n (U n t) u /\
        lh_cut_addresses S m wide ps (\i. lh_sub s (lh_inst rho (lh_catalogue_call vs i))) B /\
        (!p. S p ==> lh_scope l p /\ lh_eval k w r0 x p = lh_eval k v r d B /\
           ((?j more. p = lh_apps (lh_var j) more) \/
            (?c ls' more. p = lh_call c ls' more /\ MEM c (MAP lh_name wide) /\ LENGTH more = l)) /\
           ?j a. lh_scope l a /\ lh_sub s (lh_inst rho a) = B /\
                 D j (lh_weaken j a) /\ A j (lh_weaken j a) /\ U j (lh_weaken j a) = lh_weaken j p)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let u = `lh_scanned_term e (MAP lh_name fs) (lh_formals m,LENGTH (lh_pars (HD fs))) q`
  and region = `lh_scan_domain e (MAP lh_name fs) (lh_formals m,LENGTH (lh_pars (HD fs))) q hits m
                   (lh_vocab (APPEND e (lh_permit r0 (lh_headers m fs)))) r0`
  and select = `lh_target_at (lh_record_run [] (APPEND xs ys)) later params ren visits s rho B`
  and other = `\j a. ?T'. lh_appears (lh_record_run [] (APPEND xs ys)) later params ren j
                              (lh_special_term s rho j a) T'` in
  let sites = list_mk_comb (`lh_located_sites`,[region;select;u]) in
  MP_TAC(SPECL [`e:lh_item list`;`MAP lh_name fs`;`lh_formals m,LENGTH (lh_pars (HD fs))`;
    `q:lh_instance->num->num`;`hits:lh_hit list`;`m:num`;
    `lh_vocab (APPEND e (lh_permit r0 (lh_headers m fs)))`;`r0:num->num`;select;other;sites;
    `g:num`;`fs:lh_family list`;`lh_pars (HD fs)`;`ks:lh_instance list`] LH_PLACE_PAINT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_RENAMING]) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`i:num`;`a:lh_term`] THEN STRIP_TAC THEN
      MP_TAC(INST [`i:num`,`n:num`;`a:lh_term`,`t:lh_term`]
        (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_EXACT_SITE))) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(X_CHOOSE_THEN `p:lh_term` (X_CHOOSE_THEN `b:lh_term`
          (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LH_LOCATED_SITES] THEN
      MAP_EVERY EXISTS_TAC [`i:num`;`a:lh_term`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(MP_TAC o SPECL [`t:lh_term`;`n:num`])] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_PAINT_FINITE o
    fun th -> MATCH_MP th (ASSUME (list_mk_comb(region,[`n:num`;`t:lh_term`])))) THEN
  DISCH_THEN(X_CHOOSE_THEN `S:lh_term->bool` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  EXISTS_TAC `S:lh_term->bool` THEN
  REPEAT (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_LOCATED_POLICY)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]]);;
