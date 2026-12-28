let LH_K52_FEED = prove
 (`!e m r cap ps us qs f.
    lh_prepared e /\ lh_k52 e m r cap ps us qs f
    ==> !i. lh_reads (lh_vocab e) r (lh_feed lh_var qs i)`,
  REWRITE_TAC[LH_K52; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_FEED_READS THEN REWRITE_TAC[LH_READS] THEN
  SUBGOAL_THEN `lh_known e r (lh_derives e m r cap)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS];
    FIRST_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP LH_KNOWN_PREFIX o CONJ th)) THEN
    REWRITE_TAC[LH_CALL; LH_SPINE_READS] THEN MESON_TAC[]]);;

let LH_ORIGIN_PARAMETERS = prove
 (`!k:num->A->bool v w e m r cap fs ps ks hits wide q roots bundles us qs f x d N K H.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let hidden = MAP FST (lh_concat_map (lh_sibling_list q) ks) in
    let s = lh_feed lh_var qs in
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) v w /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ lh_fresh e (lh_names wide) /\
    lh_k52 sigs m r cap ps us qs f /\
    (!i. i < LENGTH qs ==> lh_eval k v r d (s i) = x i) /\
    (!c ns. ~MEM c hidden ==> lh_pure (H (lh_global c ns))) /\
    (!bs. lh_pure (H (lh_bytes bs)))
    ==> !i. i < LENGTH qs ==> x i = lh_eval k w r d (s i) /\
             lh_pure (lh_notes k w r N K H d (\j. {}) (s i))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(ASSUME_TAC o SPEC `i:num` o MATCH_MP LH_K52_FEED o CONJ th)) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`lh_feed lh_var qs i`;`lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))`;
      `k:num->A->bool`;`v:lh_symbol->A list->A`;`w:lh_symbol->A list->A`;`r:num->num`] LH_EVAL_AGREE) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MP_TAC o SPEC `d:num->A`) THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC LH_CLEAN_NOTES THEN EXISTS_TAC `MAP FST (lh_concat_map (lh_sibling_list q) ks)` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MP_TAC(INST [`lh_feed lh_var qs i`,`t:lh_term`]
        (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PRIVATE_ABSENT))) THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[LH_PURE_EMPTY]]]);;
