let LH_SIGS_IN_SCOPE = prove
 (`!k:num->A->bool v e m r fs c a s.
    lh_live k (APPEND e (lh_permit r (lh_headers m fs))) v /\
    MEM (lh_sig c m a) (lh_headers m fs)
    ==> lh_meets k v s (lh_value_req c (list_of_seq r m) a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_LIVE_EXPORTS THEN
  EXISTS_TAC `APPEND e (lh_permit r (lh_headers m fs))` THEN ASM_REWRITE_TAC[LH_EXPORT] THEN
  MAP_EVERY EXISTS_TAC [`c:num`;`m:num`;`a:lh_term`;`list_of_seq (r:num->num) m`] THEN
  ASM_REWRITE_TAC[LH_PERMIT; MEM_APPEND; LENGTH_LIST_OF_SEQ; LH_GRANT_ITEM] THEN ASM_MESON_TAC[]);;

let LH_ALIAS_LIVE = prove
 (`!k:num->A->bool v u e m r cap fs wide ps h links.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_live k e v /\ lh_indexed e /\ lh_live k sigs v /\ lh_agrees (lh_vocab sigs) v u /\
    lh_check_families e m r cap wide ps h /\
    MAP lh_front wide = APPEND (MAP lh_front fs) (MAP (lh_private_front ps) links) /\
    (!c us qs f. MEM (c,us,qs,f) links ==>
      u (lh_global c (list_of_seq r m)) [] IN
        lh_el k (lh_eval k v r (\j. lh_star k) (lh_header (lh_special ps us qs f))))
    ==> lh_live k (APPEND e (lh_permit r (lh_headers m wide))) u`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_agrees (lh_vocab e) (v:lh_symbol->A list->A) u` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_AGREES; LH_VOCAB_APPEND; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_fresh e (lh_names wide) /\ lh_prepared e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_CHECK_FAMILIES; LH_LIVE]; ALL_TAC] THEN
  MATCH_MP_TAC LH_SIGS_LIVE THEN EXISTS_TAC `v:lh_symbol->A list->A` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LH_ONLY_SIGS; LH_HEADERS; MEM_MAP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MEM_EXISTS_EL]) THEN
    ASM_MESON_TAC[LH_FRESH_HEADER_AT];
    REWRITE_TAC[LH_HEADERS; MEM_MAP; injectivity "lh_item"] THEN MESON_TAC[];
    ASM_MESON_TAC[LH_HEADER_SCOPE];
    REPEAT GEN_TAC THEN DISCH_TAC] THEN
  MP_TAC(SPECL [`wide:lh_family list`;`fs:lh_family list`;`ps:lh_entry list`;
    `links:(num#lh_level list#lh_term list#lh_family)list`;`m:num`;`c:num`;`n:num`;`a:lh_term`]
    LH_FRONT_SIGNATURES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC LH_SIGS_IN_SCOPE THEN MAP_EVERY EXISTS_TAC [`e:lh_item list`;`fs:lh_family list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_LIVE_AGREE];
    MATCH_MP_TAC LH_SIGS_KEY THEN MAP_EVERY EXISTS_TAC [`v:lh_symbol->A list->A`;`e:lh_item list`;`cap:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[LH_CHECK_FAMILIES; GSYM ALL_MEM; LH_HEADER_OK; LET_DEF;
        LET_END_DEF; LH_HEADERS; MEM_MAP; injectivity "lh_item"]) THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]]]);;
