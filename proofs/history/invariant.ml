let LH_MANIFEST_VALUES = prove
 (`!k:num->A->bool w e r. ~MEM lh_templates e ==>
    (lh_signature k w r (lh_manifest e) <=> lh_values k w r e)`,
  REWRITE_TAC[LH_SIGNATURE; GSYM ALL_MEM; LH_MANIFEST_MEM; LH_VALUES] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[LH_EXPORT] THEN MESON_TAC[]);;

let LH_PAGES_SUPPORT = prove
 (`!e c n a b ss cap. lh_prepared e /\ lh_fresh e [c] /\
    ALL (\s. lh_ordinary_ok e s cap c n a b) ss
    ==> lh_env_support (APPEND e (lh_pages c n a b ss))`,
  REWRITE_TAC[LH_ENV_SUPPORT; GSYM ALL_MEM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`c:num`;`n:num`;`a:lh_term`;`b:lh_body`;
    `ss:(num->num)list`;`j:lh_request`] LH_PAGES_EXPORT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s:num->num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THENL
   [ASM_MESON_TAC[LH_REQUEST_MONO; LH_VOCAB_APPEND; LH_PREPARED; LH_ENV_SUPPORT];
    DISCH_TAC] THEN
  SUBGOAL_THEN `lh_global c (list_of_seq s n) IN lh_vocab (APPEND e (lh_pages c n a b ss))`
  ASSUME_TAC THENL
   [REWRITE_TAC[LH_VOCAB; IN_ELIM_THM] THEN DISJ1_TAC THEN
    REWRITE_TAC[MEM_APPEND; LH_PAGES_INFO] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[LH_SUPPORTED; LH_ORDINARY_KEYS; LH_READS_MONO; LH_VOCAB_APPEND]]);;

let LH_PAGES_VALUES = prove
 (`!k:num->A->bool w raw e c n a b ss cap r v.
    oc_sizes k /\ lh_prepared e /\ lh_fresh e [c] /\
    (!s. lh_realization k w e n s cap) /\
    ALL (\s. lh_ordinary_ok e s cap c n a b) ss /\
    lh_raw_test k w raw (lh_pages c n a b ss) (lh_ordinary c n a b) /\
    v = lh_update k w raw c b (lh_pages c n a b ss)
    ==> lh_values k v r (APPEND e (lh_pages c n a b ss))`,
  REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_agrees (lh_vocab e) (w:lh_symbol->A list->A) v /\ ~MEM lh_templates e`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_UPDATE_OLD; LH_PREPARED; LH_REGISTER]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_signature (k:num->A->bool) v r (lh_manifest e)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
      `r:num->num`;`e:lh_item list`;`lh_pages c n a b ss`;`[]:lh_request list`] LH_MANIFEST_STABLE) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[LH_PREPARED; LH_REALIZATION; LH_MANIFEST_VALUES];
      REWRITE_TAC[APPEND_NIL; LH_SIGNATURE; ALL] THEN MESON_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `~MEM lh_templates (APPEND e (lh_pages c n a b ss))`
  (fun th -> ONCE_REWRITE_TAC[GSYM(MATCH_MP LH_MANIFEST_VALUES th)] THEN
             REWRITE_TAC[LH_SIGNATURE; GSYM ALL_MEM; LH_MANIFEST_MEM]) THENL
   [ASM_REWRITE_TAC[MEM_APPEND; LH_PAGES_INFO]; ALL_TAC] THEN
  X_GEN_TAC `j:lh_request` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`c:num`;`n:num`;`a:lh_term`;`b:lh_body`;
    `ss:(num->num)list`;`j:lh_request`] LH_PAGES_EXPORT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_PREPARED]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s:num->num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THENL
   [ASM_MESON_TAC[LH_SIGNATURE; ALL_MEM; LH_MANIFEST_MEM];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`raw:lh_symbol->A`;`e:lh_item list`;
     `n:num`;`s:num->num`;`cap:num`;`c:num`;`a:lh_term`;`b:lh_body`;
     `lh_pages c n a b ss`;`r:num->num`;`v:lh_symbol->A list->A`] LH_NEW_KEY) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LH_PAGES_INFO] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;
