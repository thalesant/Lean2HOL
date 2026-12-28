(* Test the later scan at this exact application. The certification
   condition is automatic at subterms of the supplied field. *)
let LH_SPECIAL_TERM = new_definition
 `lh_special_term s rho n t = lh_sub (ITER n lh_lift s) (lh_inst rho t)`;;

let LH_TARGET_AT = new_definition
 `lh_target_at now later params ren visits s rho B n t <=>
    let z = lh_special_term s rho n t in
    lh_visits_in now later params ren visits n z /\
    lh_appears now later params ren n z B`;;

let LH_LOCATED_SITES = new_definition
 `lh_located_sites (D:num->lh_term->bool) A U p <=>
    ?n t. D n t /\ A n t /\ U n t = lh_weaken n p`;;

let LH_EXACT_SITE = prove
 (`!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits nr names B n t.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps in
    let D = lh_scan_domain e old (ls,l) q hits m (lh_vocab sigs) r0 in
    let A = lh_target_at now later params ren visits s rho B in
    let U = lh_scanned_term e old (ls,l) q in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < l /\ ~lh_from_args names s B /\
    lh_agrees (lh_vocab sigs) w v /\ ALL (lh_hit_value k w r0 x (ls,l) q) hits /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    (!i. i < l ==> lh_eval k v r d (s i) = x i) /\ D n t /\ A n t
    ==> ?p a. t = lh_weaken n a /\ U n t = lh_weaken n p /\
        lh_scope l a /\ lh_scope l p /\ lh_sub s (lh_inst rho a) = B /\
        lh_eval k w r0 x p = lh_eval k v r d B /\ ~lh_absent (MAP lh_name wide) p /\
        ((?j more. p = lh_apps (lh_var j) more) \/
         (?c ls' more. p = lh_call c ls' more /\ MEM c (MAP lh_name wide) /\ LENGTH more = l)) /\
        (!i h bs js. i < LENGTH wide /\
           lh_call (lh_name (EL i wide)) ls bs = lh_weaken h p /\
           (?extra. APPEND (lh_vars l h) js = APPEND bs extra)
           ==> bs = lh_vars l h /\ a = lh_catalogue_call vs i /\
               lh_sub s (lh_inst rho (lh_catalogue_call vs i)) = B) /\
        (!P g. P p ==> lh_painted P g n (U n t) (lh_const_tm g []))`,
  REWRITE_TAC[LH_SCAN_DOMAIN; LH_TARGET_AT; LH_APPEARS; LH_EXACT_HIT; LH_SPECIAL_TERM;
    LH_SCANNED_TERM; LH_VISITS_IN; LET_DEF; LET_END_DEF; SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBST_ALL_TAC(SYM (ASSUME `lh_call f us qs = B`)) THEN
  MP_TAC(INST [`gs':lh_family list`,`hs:lh_family list`;`qs:lh_term list`,`args:lh_term list`;
     `MAP (lh_weaken n) qs`,`zs:lh_term list`;`[]:lh_term list`,`tail:lh_term list`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_MARKED_BOUNDARY))) THEN
  REWRITE_TAC[LH_APPS] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_MESON_TAC[LH_WEAKEN_CALL]];
    DISCH_THEN(X_CHOOSE_THEN `a:lh_term` (X_CHOOSE_THEN `p:lh_term`
      (X_CHOOSE_THEN `rest:lh_term list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))] THEN
  SUBGOAL_THEN `rest:lh_term list = []` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[MAP_EQ_NIL]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_APPS; MAP]) THEN
  MAP_EVERY EXISTS_TAC [`p:lh_term`;`a:lh_term`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P:lh_term->bool`;`g:num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ALL2; LH_APPS] o SPECL
    [`P:lh_term->bool`;`g:num`;`[]:lh_term list`]) THEN FIRST_ASSUM ACCEPT_TAC);;

let LH_LOCATED_POLICY = prove
 (`!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits nr names B S.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps in
    let D = lh_scan_domain e old (ls,l) q hits m (lh_vocab sigs) r0 in
    let A = lh_target_at now later params ren visits s rho B in
    let U = lh_scanned_term e old (ls,l) q in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < l /\ ~lh_from_args names s B /\
    lh_agrees (lh_vocab sigs) w v /\ ALL (lh_hit_value k w r0 x (ls,l) q) hits /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    (!i. i < l ==> lh_eval k v r d (s i) = x i) /\ S SUBSET lh_located_sites D A U
    ==> lh_cut_addresses S m wide ps (\i. lh_sub s (lh_inst rho (lh_catalogue_call vs i))) B /\
        (!p. S p ==> lh_scope l p /\ lh_eval k w r0 x p = lh_eval k v r d B /\
           ((?j more. p = lh_apps (lh_var j) more) \/
            (?c ls' more. p = lh_call c ls' more /\ MEM c (MAP lh_name wide) /\ LENGTH more = l)) /\
           ?n a. lh_scope l a /\ lh_sub s (lh_inst rho a) = B /\
                 D n (lh_weaken n a) /\ A n (lh_weaken n a) /\ U n (lh_weaken n a) = lh_weaken n p)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; SUBSET; IN; LH_LOCATED_SITES; LH_CUT_ADDRESSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `p:lh_term` o check (fun th -> free_in `S:lh_term->bool` (concl th))) THEN
  DISCH_THEN(fun th -> X_CHOOSE_THEN `depth:num` STRIP_ASSUME_TAC (MATCH_MP th (ASSUME `(S:lh_term->bool) p`))) THEN
  (MP_TAC(INST [`depth:num`,`n:num`] (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_EXACT_SITE))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `p':lh_term` (X_CHOOSE_THEN `a:lh_term`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))]) THEN
  (SUBGOAL_THEN `p':lh_term = p` SUBST_ALL_TAC THENL
   [GEN_REWRITE_TAC BINOP_CONV [GSYM (SPEC `depth:num` LH_WEAKEN_CANCEL)] THEN ASM_MESON_TAC[]; ALL_TAC]) THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`i:num`;`n:num`;`bs:lh_term list`;`js:lh_term list`]) THEN
    ASM_MESON_TAC[];
    REPEAT (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    MAP_EVERY EXISTS_TAC [`depth:num`;`a:lh_term`] THEN
    SUBST_ALL_TAC(ASSUME `t = lh_weaken depth a`) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
