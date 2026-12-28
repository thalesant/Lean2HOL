let LH_WIDE_VOCAB = prove
 (`!e m r fs ps ks hits wide q roots bundles.
    lh_renaming e m fs ps ks hits wide q roots bundles
    ==> lh_vocab (APPEND e (lh_permit r (lh_headers m fs))) SUBSET
        lh_vocab (APPEND e (lh_permit r (lh_headers m wide)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SUBSET] THEN GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `f:lh_family` STRIP_ASSUME_TAC)
    o MATCH_MP LH_HEADER_VOCAB) THENL
   [ASM_MESON_TAC[LH_VOCAB_APPEND; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MEM_EXISTS_EL]) THEN
  MP_TAC(INST [`ks:lh_instance list`,`keys:lh_instance list`] (SPEC_ALL LH_ROOT_FRONT)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`wide:lh_family list`;`i:num`] LH_ROOT_KEY) THEN
  ASM_REWRITE_TAC[]);;

let LH_PRIVATE_KEY = prove
 (`!e m r fs ps ks hits wide q roots bundles gs us qs f.
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs
    ==> lh_global (q (lh_nested gs us qs) (lh_name f)) (list_of_seq r m) IN
         lh_vocab (APPEND e (lh_permit r (lh_headers m wide)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM ((q:lh_instance->num->num) (lh_nested gs us qs) (lh_name f))
                   (MAP lh_name wide)` MP_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o MATCH_MP LH_FRONT_NAMES o MATCH_MP LH_RENAMING_ORDER) THEN
    REWRITE_TAC[MEM_APPEND] THEN DISJ2_TAC THEN REWRITE_TAC[MEM_MAP] THEN
    EXISTS_TAC `((q:lh_instance->num->num) (lh_nested gs us qs) (lh_name f),us,qs,f)` THEN
    REWRITE_TAC[FST; LH_PRIVATE_AT] THEN ASM_MESON_TAC[];
    REWRITE_TAC[MEM_MAP] THEN STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MEM_EXISTS_EL] o
      check (fun th -> rand(concl th) = `wide:lh_family list`)) THEN
    ASM_SIMP_TAC[LH_ROOT_KEY]]);;

let LH_ALIAS_REBASE = prove
 (`!k:num->A->bool v w e m r cap fs ps ks hits wide q roots bundles gs us qs f d.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let c = q (lh_nested gs us qs) (lh_name f) in
    let t = lh_call c (lh_formals m) (lh_vars (LENGTH ps) 0) in
    let b = lh_call (lh_name f) us qs in
    lh_renaming e m fs ps ks hits wide q roots bundles /\ MEM (lh_nested gs us qs) ks /\ MEM f gs /\
    lh_prepared sigs /\ lh_k52 sigs m r cap ps us qs f /\ lh_agrees (lh_vocab exp) v w /\
    lh_eval k v r d t = lh_eval k v r d b
    ==> lh_eval k w r d t = lh_eval k w r d b`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `sigs = APPEND e (lh_permit r (lh_headers m fs))` THEN
  ABBREV_TAC `exp = APPEND e (lh_permit r (lh_headers m wide))` THEN
  SUBGOAL_THEN `lh_reads (lh_vocab sigs) r (lh_call (lh_name f) us qs)` ASSUME_TAC THENL
   [SUBGOAL_THEN `lh_known sigs r (lh_derives sigs m r cap)` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS; LH_DERIVATION_SUPPORT];
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_K52]) THEN
      ASM_MESON_TAC[LH_KNOWN_PREFIX]]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_agrees (lh_vocab sigs) (v:lh_symbol->A list->A) w` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL LH_WIDE_VOCAB) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_AGREES; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `lh_reads (lh_vocab exp) r
    (lh_call ((q:lh_instance->num->num) (lh_nested gs us qs) (lh_name f))
      (lh_formals m) (lh_vars (LENGTH (ps:lh_entry list)) 0))` ASSUME_TAC THENL
   [REWRITE_TAC[LH_CALL; LH_SPINE_READS; LH_READS; LH_FORMAL_KEY] THEN CONJ_TAC THENL
     [MP_TAC(SPEC_ALL LH_PRIVATE_KEY) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[LH_VARS; GSYM ALL_MEM; LH_MEM_REVERSE] THEN GEN_TAC THEN
      REWRITE_TAC[MEM_EXISTS_EL; LENGTH_LIST_OF_SEQ] THEN STRIP_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ; LH_READS]];
    ALL_TAC] THEN
  ASM_MESON_TAC[LH_EVAL_AGREE]);;

let LH_REBASED_HITS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d z.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_agrees (lh_vocab exp) u z
    ==> lh_live k exp z /\ lh_agrees (lh_vocab sigs) u z /\
        ALL (lh_hit_value k z r d (lh_formals m,LENGTH ps) q) hits`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ORIGIN_ACCESS)) THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_COMPARISON_LIVE)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_LIVE_AGREE];
    MP_TAC(INST [`lh_pars (HD fs)`,`ps:lh_entry list`] (SPEC_ALL LH_WIDE_VOCAB)) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_AGREES; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ALIAS_HITS) THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`fs:lh_family list`;`ks:lh_instance list`] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CURRENT_COPY_CONTEXT)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`xs:A list`;`d:num->A`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ALIAS_REBASE) THEN
  MAP_EVERY EXISTS_TAC
   [`lh_comparison_table (k:num->A->bool) w e m r cap fs wide (lh_pars (HD fs))
       (lh_height (HD fs)) vs ks q`;`e:lh_item list`;`cap:num`;`fs:lh_family list`;
    `ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `roots:lh_family list`;`bundles:(lh_family list)list`] THEN
  ASM_SIMP_TAC[]);;
