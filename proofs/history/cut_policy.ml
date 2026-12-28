(* One earlier site, before choosing binder tests. The old and new
   private vocabularies need no mutual disjointness. *)
let LH_HISTORY_CUT_POLICY = prove
 (`!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits hs us args f n zs a p nr names.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps and priv = MAP FST (lh_concat_map (lh_sibling_list q) ks) in
    let t = lh_weaken n a and B = lh_call f us args in
    let site = lh_walk e old (ls,l) q n [] [] t in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    MEM (lh_found (lh_nested hs us args) f n zs) visits /\
    (!c. lh_named e c ==> ~MEM c names) /\
    lh_scope l a /\ lh_uscope m t /\ lh_reads (lh_vocab sigs) r0 t /\
    ~lh_absent names (lh_inst rho t) /\ lh_sub s (lh_inst rho a) = B /\
    (!u. MEM u (FST site) ==> MEM u hits) /\ SND site = lh_weaken n p /\
    lh_agrees (lh_vocab sigs) w v /\ ALL (lh_hit_value k w r0 x (ls,l) q) hits /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    (!i. i < l ==> lh_eval k v r d (s i) = x i)
    ==> lh_eval k w r0 x p = lh_eval k v r d B /\
        ~lh_absent (MAP lh_name wide) p /\
        ((?j more. p = lh_apps (lh_var j) more) \/
         (?c ls' more. p = lh_call c ls' more /\ MEM c (MAP lh_name wide) /\ LENGTH more = l)) /\
        (!i h bs js. i < LENGTH wide /\
           lh_call (lh_name (EL i wide)) ls bs = lh_weaken h p /\
           (?tail. APPEND (lh_vars l h) js = APPEND bs tail)
           ==> bs = lh_vars l h /\ a = lh_catalogue_call vs i /\
               lh_sub s (lh_inst rho (lh_catalogue_call vs i)) = B)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_INST_ABSENT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let e = `e:lh_item list` and m = `m:num` and r0 = `r0:num->num` and fs = `fs:lh_family list`
  and ps = `lh_pars (HD fs)` and n = `n:num` and q = `q:lh_instance->num->num`
  and t = `lh_weaken n a` in
  let mid = [`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`] in
  let last = [q;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let p = `lh_formals m,LENGTH (lh_pars (HD fs))` in
  let use th = MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] in
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_FRONT_NAMES o MATCH_MP LH_RENAMING_ORDER) THEN
  SUBGOAL_THEN `lh_fresh e (lh_names fs) /\ lh_fresh e (lh_names wide)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_CHECK_FAMILIES]; ALL_TAC] THEN
  SUBGOAL_THEN `~lh_absent (MAP lh_name fs) (lh_weaken n a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_WRITTEN_NAMES]; ALL_TAC] THEN
  MP_TAC(SPECL ([e;m;r0;fs;ps] @ mid @ last @ [n;`a:lh_term`;`p:lh_term`]) LH_SITE_CONTENT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `lh_discovery e (MAP lh_name fs) (lh_formals m,LENGTH (lh_pars (HD fs)))
      q fs (lh_pars (HD fs)) ks hits` ASSUME_TAC THENL
   [ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_sub (ITER n lh_lift s) (lh_inst rho (lh_weaken n a)) = lh_call f us zs`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> FIRST_ASSUM(fun a ->
      ASSUME_TAC(MATCH_MP LH_HIT_WEAKEN (CONJUNCT1(MATCH_MP LH_DISCOVERED (CONJ th a)))))) THEN
    SUBGOAL_THEN `lh_inst rho (lh_weaken n a) = lh_weaken n (lh_inst rho a)` SUBST1_TAC THENL
     [REWRITE_TAC[LH_INST; LH_WEAKEN; LH_RENAME_MAP];
      REWRITE_TAC[LH_LIFT_WEAKEN; ASSUME `lh_sub s (lh_inst rho a) = lh_call f us args`] THEN
      CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
  use (SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `ys:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;e;m;r0;fs;q;
    `ks:lh_instance list`;`hits:lh_hit list`;n;t;`ITER n lh_lift s`;`rho:num->lh_level`;
    `f:num`;`us:lh_level list`;`zs:lh_term list`;`later:num list`;`params:lh_level list#num`;
    `ren:lh_instance->num->num`;`gs:lh_family list`;`pars:lh_entry list`;`keys:lh_instance list`;
    `visits:lh_hit list`;`hs:lh_family list`;`args:lh_term list`;`nr:num list`] LH_HISTORY_SPINE) THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP LH_LOWER_SPINE (REWRITE_RULE[ASSUME
    `SND (lh_walk e (MAP lh_name fs) (lh_formals m,LENGTH (lh_pars (HD fs))) q n [] [] (lh_weaken n a)) =
      lh_weaken n p`] th))) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
      r0;`x:num->A`;`r:num->num`;`d:num->A`;`s:num->lh_term`;`rho:num->lh_level`;
      m;`LENGTH (lh_pars (HD fs))`;`lh_vocab (APPEND e (lh_permit r0 (lh_headers m fs)))`;
      e;`MAP lh_name fs`;p;q;n;`a:lh_term`;`p:lh_term`] LH_INSTALLED_CUT_VALUE) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_MESON_TAC[LH_WEAKEN; LH_READS_RENAME; LH_USCOPE; LH_RENAME_PARAMS; ALL_MEM];
      ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `MAP lh_name wide = APPEND (MAP lh_name fs)
      (MAP FST (lh_concat_map (lh_sibling_list q) ks))`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL ([e;m;r0;`cap:num`;fs;ps;`lh_height (HD fs)`] @ mid @ [`vs:lh_view list`] @ last @
    [`i:num`;n;`a:lh_term`;`p:lh_term`;`h:num`;`bs:lh_term list`;`js:lh_term list`]) LH_CUT_ENDPOINT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
    MP_TAC(ASSUME `lh_sub s (lh_inst rho a) = lh_call f us args`) THEN MESON_TAC[]]);;

(* The site, its exact position before marking and its lifted suffix
   remain in the conclusion alongside the conditions on the cut. *)
let LH_MARKED_BOUNDARY = prove
 (`!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits hs us args f n zs t tail nr names.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps and B = lh_call f us args in
    let scan = \u. lh_walk e old (ls,l) q n [] [] u in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    MEM (lh_found (lh_nested hs us args) f n zs) visits /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < l /\
    lh_scope (n+l) t /\ lh_uscope m t /\ lh_reads (lh_vocab sigs) r0 t /\
    (!u. MEM u (FST (scan t)) ==> MEM u hits) /\
    lh_sub (ITER n lh_lift s) (lh_inst rho t) = lh_apps (lh_call f us zs) tail /\
    ~lh_from_args names s B /\
    lh_agrees (lh_vocab sigs) w v /\ ALL (lh_hit_value k w r0 x (ls,l) q) hits /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    (!i. i < l ==> lh_eval k v r d (s i) = x i)
    ==> ?a p rest.
        t = lh_apps (lh_weaken n a) rest /\
        tail = MAP (lh_sub (ITER n lh_lift s) o lh_inst rho) rest /\
        lh_scope l a /\ lh_scope l p /\ lh_sub s (lh_inst rho a) = B /\
        SND (scan (lh_weaken n a)) = lh_weaken n p /\
        lh_eval k w r0 x p = lh_eval k v r d B /\ ~lh_absent (MAP lh_name wide) p /\
        ((?j more. p = lh_apps (lh_var j) more) \/
         (?c ls' more. p = lh_call c ls' more /\ MEM c (MAP lh_name wide) /\ LENGTH more = l)) /\
        (!i h bs js. i < LENGTH wide /\
           lh_call (lh_name (EL i wide)) ls bs = lh_weaken h p /\
           (?extra. APPEND (lh_vars l h) js = APPEND bs extra)
           ==> bs = lh_vars l h /\ a = lh_catalogue_call vs i /\
               lh_sub s (lh_inst rho (lh_catalogue_call vs i)) = B) /\
        (!P g more. P p /\ ALL2 (lh_painted P g n) (MAP (\u. SND (scan u)) rest) more
           ==> lh_painted P g n (SND (scan t)) (lh_apps (lh_const_tm g []) more))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `ys:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`later:num list`;
    `params:lh_level list#num`;`ren:lh_instance->num->num`;`gs:lh_family list`;
    `pars:lh_entry list`;`keys:lh_instance list`;`visits:lh_hit list`;`hs:lh_family list`;
    `us:lh_level list`;`args:lh_term list`;`f:num`;`n:num`;`zs:lh_term list`;
    `t:lh_term`;`LENGTH (lh_pars (HD fs))`;`s:num->lh_term`;`rho:num->lh_level`;
    `names:num list`;`MAP lh_name fs`;`lh_formals m`;`q:lh_instance->num->num`;
    `tail:lh_term list`] LH_DISCOVERY_CUT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM (ASSUME `e = lh_record_run [] xs`)] THEN
  DISCH_THEN(X_CHOOSE_THEN `piece:lh_term` (X_CHOOSE_THEN `rest:lh_term list`
    (X_CHOOSE_THEN `a:lh_term` (X_CHOOSE_THEN `p:lh_term`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  SUBST_ALL_TAC(ASSUME `piece = lh_weaken n a`) THEN
  MAP_EVERY EXISTS_TAC [`a:lh_term`;`p:lh_term`;`rest:lh_term list`] THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_CUT_POLICY)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[LH_SPINE_USCOPE];
      ASM_MESON_TAC[LH_READS_APPS];
      ASM_MESON_TAC[LH_WALK_PREFIX_HITS]];
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
