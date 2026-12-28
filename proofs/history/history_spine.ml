let LH_CUT_ORIGINAL = prove
 (`!e fs f. lh_prepared e /\ lh_fresh e (lh_names fs) /\ MEM f (MAP lh_name fs)
    ==> ~(?gs. lh_older e f gs)`,
  REWRITE_TAC[LH_PREPARED; LH_REGISTER; LH_OLDER; LH_FRESH; LH_NAMES; MEM_APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?g. lh_listed e g /\ f = lh_name g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LISTED; MEM_MAP]; ASM_MESON_TAC[]]);;

let LH_CUT_REGISTER = prove
 (`!xs ys limit fs f gs j t e r m zs.
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\ lh_prepared e /\
    lh_older (lh_record_run [] (APPEND xs ys)) f gs /\
    lh_reads (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) r t /\
    t = lh_call f j zs /\ ~MEM f (MAP lh_name fs)
    ==> lh_older e f gs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_named e f` ASSUME_TAC THENL
   [MP_TAC(SPECL [`e:lh_item list`;`r:num->num`;`m:num`;`fs:lh_family list`;`f:num`]
     LH_HEADER_ONLY) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    UNDISCH_TAC `lh_reads (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) r t` THEN
    REWRITE_TAC[ASSUME `t = lh_call f j zs`; LH_CALL; LH_READS_APPS; LH_READS] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LH_OLDER_REFLECT THEN
  MAP_EVERY EXISTS_TAC [`ys:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_PROGRAM_APPEND]) THEN ASM_REWRITE_TAC[]);;

let LH_HISTORY_SPINE = prove
 (`!xs ys limit e m r fs q ks hits n t s rho f us zs later params ren gs pars keys visits hs args nr.
    let ps = lh_pars (HD fs) and names = MAP lh_name fs in
    let p = (lh_formals m,LENGTH ps) in
    let priv = MAP FST (lh_concat_map (lh_sibling_list q) ks) in
    let a = SND (lh_walk e names p q n [] [] t) and now = lh_record_run [] (APPEND xs ys) in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_fresh e (lh_names fs) /\ MEM (lh_block m fs nr) now /\
    lh_discovery now later params ren gs pars keys visits /\
    MEM (lh_found (lh_nested hs us args) f n zs) visits /\
    lh_sub s (lh_inst rho t) = lh_call f us zs /\ ~lh_absent names t /\
    lh_reads (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) r t /\
    lh_discovery e names p q fs ps ks hits /\
    (!u. MEM u (FST (lh_walk e names p q n [] [] t)) ==> MEM u hits)
    ==> (?i more. a = lh_apps (lh_var i) more) \/
        ?c vs more. a = lh_call c vs more /\ MEM c (APPEND names priv) /\ LENGTH more = LENGTH ps`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun a ->
    STRIP_ASSUME_TAC(MATCH_MP LH_HIT_ARITY (CONJ th a)))) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CUT_SPINE) THEN
  MAP_EVERY EXISTS_TAC [`s:num->lh_term`;`rho:num->lh_level`;`f:num`;
    `us:lh_level list`;`zs:lh_term list`;`hits:lh_hit list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `fs = hs:lh_family list` SUBST1_TAC THENL
       [MATCH_MP_TAC LH_OLDER_UNIQUE THEN MAP_EVERY EXISTS_TAC
         [`APPEND xs ys:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`f:num`] THEN
        ASM_MESON_TAC[LH_OLDER]; FIRST_ASSUM ACCEPT_TAC];
      ASM_MESON_TAC[LH_CUT_ORIGINAL]];
    STRIP_TAC THEN EXISTS_TAC `hs:lh_family list` THEN ASM_MESON_TAC[LH_CUT_REGISTER];
    SUBST_ALL_TAC (ASSUME `e = lh_record_run [] xs`) THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PAST_ARITY) THEN
    MAP_EVERY EXISTS_TAC [`ys:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
      `later:num list`;`params:lh_level list#num`;`ren:lh_instance->num->num`;
      `gs:lh_family list`;`pars:lh_entry list`;`keys:lh_instance list`;`visits:lh_hit list`;
      `hs:lh_family list`;`us:lh_level list`;`args:lh_term list`;`n:num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
