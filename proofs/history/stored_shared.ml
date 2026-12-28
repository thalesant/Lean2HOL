let LH_STORED_CUT = prove
 (`!k:num->A->bool y e n r cap ps vs v i pair.
    let p = lh_derives e n r cap and sh = lh_shared ps vs v in
    let maj = lh_major_tel (EL i vs) (lh_width vs) in
    oc_sizes k /\ lh_live k e y /\ lh_stored_sig ps vs v r cap p i pair
    ==> ?ds ts. FST pair = APPEND ds ts /\
      p (lh_ctx sh) /\ p (lh_ctx ds) /\
      lh_align r cap p [] sh ds /\ lh_align r cap p sh maj ts /\
      lh_binders ds /\ LENGTH ds = LENGTH sh /\
      (!d xs u. lh_walk_fields k y r d ds xs u <=> lh_walk_fields k y r d sh xs u) /\
      (!d xs u. lh_fits k y r sh d ==>
         (lh_walk_fields k y r d ts xs u <=> lh_walk_fields k y r d maj xs u))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_STORED_SIG; LH_PEER_TEL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ALIGN_CUT) THEN
  MAP_EVERY EXISTS_TAC [`xs:lh_entry list`;`ys:lh_entry list`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND; ASSUME `FST (pair:lh_entry list#lh_term) = APPEND xs ys`]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[LH_CTX_INIT]; ASM_MESON_TAC[LH_CTX_INIT];
    ASM_MESON_TAC[LH_ALIGN_BINDERS]; ASM_MESON_TAC[LH_ALIGN_ARITY];
    REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC LH_ALIGN_WALK THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`n:num`;`cap:num`;`[]:lh_entry list`] THEN
    ASM_MESON_TAC[LH_LIVE; LH_FITS_EMPTY];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC LH_ALIGN_WALK THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`n:num`;`cap:num`;`lh_shared ps vs v`] THEN
    ASM_MESON_TAC[LH_LIVE]]);;

let LH_FITS_CANONICAL = prove
 (`!ds k:num->A->bool y r n t u d.
    lh_binders ds /\ lh_scoped n [] (lh_close ds t) /\ lh_fits k y r ds u
    ==> let xs = REVERSE (list_of_seq u (LENGTH ds)) in
        lh_walk_fields k y r d ds xs (lh_row_values d xs) /\
        (!i. i < LENGTH ds ==> lh_row_values d xs i = u i)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_SCOPED; LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ds:lh_entry list`;`k:num->A->bool`;`y:lh_symbol->A list->A`;
    `r:num->num`;`[]:lh_entry list`;`u:num->A`] LH_FITS_READ) THEN
  ASM_REWRITE_TAC[APPEND] THEN DISCH_THEN(X_CHOOSE_THEN `q:num->A`
    (X_CHOOSE_THEN `zs:A list` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_WALK_SEQUENCE) THEN
  MP_TAC(ISPECL [`ds:lh_entry list`;`k:num->A->bool`;`y:lh_symbol->A list->A`;
    `r:num->num`;`r:num->num`;`q:num->A`;`d:num->A`;`n:num`;`0`;`t:lh_term`;
    `[]:lh_term list`] LH_SCOPE_PARALLEL) THEN
  ASM_REWRITE_TAC[LH_APPS; LT] THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`zs:A list`;`[]:A list`] (MATCH_MP LH_PARALLEL_WALK th))) THEN
  REWRITE_TAC[MAP] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [EXISTS_TAC `u:num->A` THEN ASM_REWRITE_TAC[]; DISCH_THEN CHOOSE_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_WALK_STACK) THEN
  SUBST_ALL_TAC (ASSUME `e = lh_row_values (d:num->A) zs`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBST1_TAC(CONJUNCT2(MATCH_MP LH_WALK_STACK
    (ASSUME `lh_walk_fields (k:num->A->bool) y r q ds zs u`))) THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[LH_ROW_VALUES]);;

let LH_STORED_SHARED = prove
 (`!k:num->A->bool y e exp m n r cap ps h wide vs v peers tys rows i.
    let p = lh_derives e n r cap and sh = lh_shared ps vs v in
    let maj = lh_major_tel (EL i vs) (lh_width vs) and pair = EL i tys in
    oc_sizes k /\ lh_live k e y /\
    lh_pack_ok e exp m r cap ps h wide vs (lh_peers n v peers tys rows) /\ i < LENGTH vs
    ==> i < LENGTH tys /\ lh_stored_sig ps vs v r cap p i pair /\
      ?ds ts. FST pair = APPEND ds ts /\ p (lh_ctx sh) /\ p (lh_ctx ds) /\
        lh_align r cap p [] sh ds /\ lh_align r cap p sh maj ts /\
        lh_binders ds /\ LENGTH ds = LENGTH sh /\
        (!u. lh_fits k y r ds u ==>
          let xs = REVERSE (list_of_seq u (LENGTH ds)) and d = \i. lh_star k in
          lh_walk_fields k y r d sh xs (lh_row_values d xs) /\
          lh_fits k y r sh (lh_row_values d xs) /\
          (!j. j < LENGTH sh ==> lh_row_values d xs j = u j)) /\
        (!d xs u. lh_walk_fields k y r d ds xs u <=> lh_walk_fields k y r d sh xs u) /\
        (!d xs u. lh_fits k y r sh d ==>
           (lh_walk_fields k y r d ts xs u <=> lh_walk_fields k y r d maj xs u))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PACK_OK] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let pair = `EL i (tys:(lh_entry list#lh_term)list)` in
  SUBGOAL_THEN `i < LENGTH (tys:(lh_entry list#lh_term)list) /\
     lh_stored_sig ps vs v r cap (lh_derives e n r cap) i (EL i tys)`
    STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_ORDERED_AT o
      check (fun th -> vfree_in `tys:(lh_entry list#lh_term)list` (concl th))) THEN
    REWRITE_TAC[LH_ENUM; LENGTH_LIST_OF_SEQ] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ; I_THM] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;`n:num`;
    `r:num->num`;`cap:num`;`ps:lh_entry list`;`vs:lh_view list`;`v:lh_level`;`i:num`;pair] LH_STORED_CUT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY EXISTS_TAC [`ds:lh_entry list`;`ts:lh_entry list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ds:lh_entry list`;`k:num->A->bool`;`y:lh_symbol->A list->A`;`r:num->num`;`n:num`;
    `lh_close ts (SND (EL i (tys:(lh_entry list#lh_term)list)))`;`u:num->A`;
    `\i:num. lh_star (k:num->A->bool)`] LH_FITS_CANONICAL) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [REWRITE_RULE[LET_DEF; LET_END_DEF; LH_FORM; LH_TYPE_EQ] LH_STORED_SIG]) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LH_EQ_SUPPORT o
      check (fun th -> vfree_in `tys:(lh_entry list#lh_term)list` (concl th))) THEN
    ASM_REWRITE_TAC[ALL; LH_CLOSE; ITLIST_APPEND] THEN MESON_TAC[];
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`lh_shared ps vs v`;`k:num->A->bool`;`y:lh_symbol->A list->A`;`r:num->num`;
      `[]:lh_entry list`;`\i:num. lh_star (k:num->A->bool)`;
      `REVERSE (list_of_seq (u:num->A) (LENGTH (lh_shared ps vs v)))`;
      `lh_row_values (\i:num. lh_star (k:num->A->bool)) (REVERSE (list_of_seq u (LENGTH (lh_shared ps vs v))))`]
       LH_WALK_FITS) THEN ASM_REWRITE_TAC[APPEND; LH_FITS_EMPTY]]);;
