(* An alignment already checks each domain on the left. This allows
   reusing the earlier parameter walk in its own header extension. *)
let LH_ALIGN_REBASE = prove
 (`!ps k:num->A->bool w v e m b cap g qs d xs u.
    lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_align b cap (lh_derives e m b cap) g ps qs /\
    lh_walk_fields k w b d ps xs u
    ==> lh_walk_fields k v b d ps xs u`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ALIGN; LH_WALK_FIELDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_known e b (lh_derives e m b cap)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w b d a = lh_eval k v b d a` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_TYPE_EQ; LH_KNOWN_EQ; LH_EVAL_AGREE]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:lh_term`;`x:A`;`xs':A list`] THEN
  ASM_REWRITE_TAC[LH_ENTRY_INJ] THEN ASM_MESON_TAC[LH_ENTRY_INJ]);;

let LH_SITE_PARAMETERS = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js xs u.
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    lh_walk_fields k w b (\i. lh_star k) ps xs u
    ==> lh_walk_fields k v b (\i. lh_star k) qs xs u`,
  REWRITE_TAC[LH_CTOR_SITE; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (lh_con c qs ds js) (lh_ctors f)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM_EL]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]) THEN
  SUBGOAL_THEN `lh_walk_fields (k:num->A->bool) v b (\i. lh_star k) ps xs u` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_ALIGN_REBASE THEN MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;
     `e:lh_item list`;`m:num`;`cap:num`;`[]:lh_entry list`;`lh_pars f`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_LIVE; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HEADER_OK];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ps:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
     `APPEND e (lh_permit b (lh_headers m fs))`;`m:num`;`b:num->num`;`cap:num`;
     `[]:lh_entry list`;`qs:lh_entry list`;`\i:num. lh_star (k:num->A->bool)`;
     `xs:A list`;`u:num->A`] LH_ALIGN_WALK) THEN
  ASM_REWRITE_TAC[LH_FITS_EMPTY] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[LH_LIVE; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_OK]);;

let LH_SITE_EXACT = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js xs u ix ys.
    let key = list_of_seq b m in
    let a = lh_run_args k (y (lh_global (lh_name f) key) []) (APPEND xs ix) in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    y (lh_global c key) [] = lh_constructor k v m b h f j (lh_con c qs ds js) /\
    lh_walk_fields k w b (\i. lh_star k) ps xs u /\
    SND (lh_ctor_meaning k v b u (lh_con c qs ds js)) ix ys
    ==> lh_run_args k (y (lh_global c key) []) (APPEND xs ys) =
          lh_make k (lh_leval b h) a j ys /\
        lh_make k (lh_leval b h) a j ys IN lh_el k a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_CTOR_MEANING; SND; LH_FIELDS; LH_RESULTS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
    ASSUME_TAC(MATCH_MP LH_SITE_PARAMETERS (CONJ p q)))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP LH_SITE_HEADER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_ACCESS)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  SUBGOAL_THEN `lh_realization (k:num->A->bool) v
     (APPEND e (lh_permit b (lh_headers m fs))) m b cap` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE]; ALL_TAC] THEN
  let site = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`b:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;
    `h:lh_level`;`f:lh_family`;`j:num`;`c:num`;`qs:lh_entry list`;`ds:lh_entry list`;
    `js:lh_term list`] in
  MP_TAC(ISPECL site LH_CONSTRUCTOR_TERMINAL) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o SPECL [`xs:A list`;`u:num->A`;`ys:A list`;`u':num->A`] o last o CONJUNCTS) THEN
  MP_TAC(MATCH_MP LH_READ_BELOW_FIELDS
    (ASSUME `lh_walk_fields (k:num->A->bool) v b u ds ys u'`)) THEN
  MP_TAC(CONJUNCT1 (MATCH_MP LH_WALK_SEQUENCE
    (ASSUME `lh_walk_fields (k:num->A->bool) v b (\i. lh_star k) qs xs u`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[LH_RESULT_TERM; LH_RUN_CALL; LH_FORMAL_KEY; MAP_APPEND]);;

let LH_SITE_MEANING = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d u.
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    list_of_seq r m = list_of_seq b m /\
    (!i. i < LENGTH (lh_pars f) ==> d i = u i)
    ==> lh_ctor_meaning k y r d (EL j (lh_ctors f)) =
        lh_ctor_meaning k v b u (lh_con c qs ds js)`,
  REWRITE_TAC[LH_CTOR_SITE; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_ctor_meanings (k:num->A->bool) y r d f = lh_ctor_meanings k v b u f`
    MP_TAC THENL
   [TRANS_TAC EQ_TRANS `lh_ctor_meanings (k:num->A->bool) y b u f` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LH_MEANINGS_AT THEN MAP_EVERY EXISTS_TAC
       [`e:lh_item list`;`m:num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`] THEN
      ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_MEANINGS_STABLE) THEN
      MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`fs:lh_family list`;
        `ps:lh_entry list`;`h:lh_level`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_LIVE]];
    REWRITE_TAC[LH_CTOR_MEANINGS] THEN DISCH_THEN(MP_TAC o AP_TERM `EL j:((num->A)#(A list->A list->bool))list->(num->A)#(A list->A list->bool)`) THEN
    ASM_SIMP_TAC[EL_MAP]]);;
