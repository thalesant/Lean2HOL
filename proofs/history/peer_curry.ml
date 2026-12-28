let LH_ANSWER_LAW = new_definition
 `lh_answer_law (k:num->A->bool) y r ps vs v i ans <=>
    let d = \j. lh_star k in
    !xs ls ix x.
      let p = lh_row_values d xs in
      LENGTH xs = LENGTH ps /\ LENGTH ls = lh_width vs /\
      lh_walk_fields k y r d (lh_shared ps vs v) (APPEND xs ls)
        (lh_row_values d (APPEND xs ls)) /\
      lh_walk_fields k y r p (lh_indices (lh_spec (EL i vs))) ix (lh_row_values p ix) /\
      x IN lh_el k (lh_public_code k y r p vs (i,ix))
      ==> lh_motive_code k ls (i,ix) x IN lh_class k (lh_leval r v) /\
          ans xs ls ((i,ix),x) IN lh_el k (lh_motive_code k ls (i,ix) x)`;;

let LH_PEER_TERMINAL = prove
 (`!k:num->A->bool y r ps vs v i ans n u.
    let es = lh_peer_tel ps vs v i and z = lh_peer_result vs i in
    i < LENGTH vs /\ lh_binders es /\ lh_scoped n [] (lh_close es z) /\
    lh_answer_law k y r ps vs v i ans /\ lh_fits k y r es u
    ==> lh_eval k y r u z IN lh_class k (lh_leval r v) /\
        lh_peer_end ans (LENGTH ps) vs i u IN lh_el k (lh_eval k y r u z)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`lh_peer_tel ps vs v i`;`k:num->A->bool`;`y:lh_symbol->A list->A`;
    `r:num->num`;`n:num`;`lh_peer_result vs i`;`u:num->A`;`\i:num. lh_star (k:num->A->bool)`]
    LH_FITS_CANONICAL) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PEER_ARGUMENTS)
      o CONJUNCT1)] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`xs:A list`;`ls:A list`;`ix:A list`;`x:A`] o
    GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ANSWER_LAW]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`lh_peer_tel ps vs v i`;`k:num->A->bool`;`y:lh_symbol->A list->A`;
    `r:num->num`;`[]:lh_entry list`;`u:num->A`] LH_FITS_READ) THEN
  ASM_REWRITE_TAC[APPEND] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->A` (X_CHOOSE_THEN `args:A list` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `lh_walk_fields (k:num->A->bool) y r d (lh_peer_tel ps vs v i) args u` THEN
  DISCH_THEN(fun th -> SUBST1_TAC(CONJUNCT2(MATCH_MP LH_WALK_STACK th)) THEN
    SUBST1_TAC(SYM(CONJUNCT1(MATCH_MP LH_WALK_SEQUENCE th)))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ans:A list->A list->(num#A list)#A->A`;`LENGTH (ps:lh_entry list)`;
    `vs:lh_view list`;`i:num`;`d:num->A`;`xs:A list`;`ls:A list`;`ix:A list`;`x:A`]
    LH_PEER_END_READ) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`r:num->num`;
    `vs:lh_view list`;`i:num`;`lh_row_values (d:num->A) xs`;`ls:A list`;`ix:A list`;`x:A`]
    LH_PEER_RESULT_READ) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_STACK_APPEND] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[]);;

let LH_CURRIED_PEER = new_definition
 `lh_curried_peer (k:num->A->bool) y r ps vs v i ans =
    lh_curry_telescope k y r (\j. lh_star k) (lh_peer_tel ps vs v i)
      (lh_peer_end ans (LENGTH ps) vs i)`;;

let LH_PEER_CURRY = prove
 (`!k:num->A->bool y e n r cap ps vs v i pair ans.
    let start = \j. lh_star k in
    let es = lh_peer_tel ps vs v i and z = lh_peer_result vs i in
    let op = lh_curried_peer k y r ps vs v i ans in
    let ty = lh_eval k y r start (lh_peer_type ps vs v i) in
    oc_sizes k /\ lh_live k e y /\ i < LENGTH vs /\
    lh_stored_sig ps vs v r cap (lh_derives e n r cap) i pair /\
    lh_answer_law k y r ps vs v i ans
    ==> (?j. ty IN lh_class k j) /\ op IN lh_el k ty /\
        (!args u. lh_walk_fields k y r start es args u ==>
           lh_run_args k op args = lh_peer_end ans (LENGTH ps) vs i u)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PEER_TYPE; LH_CURRIED_PEER] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF; LH_FORM; LH_TYPE_EQ; LH_PEER_TYPE] LH_STORED_SIG]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_PEER_BINDERS) THEN
  SUBGOAL_THEN `lh_scoped n [] (lh_close (lh_peer_tel ps vs v i) (lh_peer_result vs i))`
    ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_EQ_SUPPORT o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "lh_peer_result")) (concl th))) THEN
    REWRITE_TAC[ALL] THEN MESON_TAC[]; ALL_TAC] THEN
  let args = [`lh_peer_tel ps vs v i`;`k:num->A->bool`;`y:lh_symbol->A list->A`;
    `e:lh_item list`;`n:num`;`r:num->num`;`cap:num`;`[]:lh_entry list`;
    `lh_peer_end (ans:A list->A list->(num#A list)#A->A) (LENGTH (ps:lh_entry list)) vs i`;
    `lh_peer_result vs i`;`lh_leval r v`] in
  let terminal = ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`r:num->num`;
    `ps:lh_entry list`;`vs:lh_view list`;`v:lh_level`;`i:num`;
    `ans:A list->A list->(num#A list)#A->A`;`n:num`] LH_PEER_TERMINAL in
  MP_TAC(ISPECL args LH_RUN_TELESCOPE) THEN MP_TAC(ISPECL args LH_TYPED_ABSTRACT) THEN
  REWRITE_TAC[LH_N2; APPEND] THEN
  let premise = REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
    [ASM_MESON_TAC[LH_LIVE]; GEN_TAC THEN DISCH_TAC THEN
     MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] terminal) THEN
     REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC] in
  ANTS_TAC THENL [premise; DISCH_THEN(X_CHOOSE_THEN `j:num`
    (MP_TAC o SPEC `\j:num. lh_star (k:num->A->bool)`))] THEN
  REWRITE_TAC[LH_FITS_EMPTY] THEN STRIP_TAC THEN
  ANTS_TAC THENL [premise; DISCH_THEN(MP_TAC o SPEC `\j:num. lh_star (k:num->A->bool)`)] THEN
  REWRITE_TAC[LH_FITS_EMPTY] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN TRY(EXISTS_TAC `j:num`) THEN FIRST_ASSUM ACCEPT_TAC);;

let LH_PEER_FULL = prove
 (`!k:num->A->bool y e n r cap ps vs v i pair ans.
    let start = \j. lh_star k in
    let op = lh_curried_peer k y r ps vs v i ans in
    let ty = lh_eval k y r start (lh_peer_type ps vs v i) in
    oc_sizes k /\ lh_live k e y /\ i < LENGTH vs /\
    lh_stored_sig ps vs v r cap (lh_derives e n r cap) i pair /\
    lh_answer_law k y r ps vs v i ans
    ==> (?j. ty IN lh_class k j) /\ op IN lh_el k ty /\
        (!xs ls ix x.
          let d = lh_row_values start xs in
          LENGTH xs = LENGTH ps /\ LENGTH ls = lh_width vs /\
          lh_walk_fields k y r start (lh_shared ps vs v) (APPEND xs ls)
            (lh_row_values start (APPEND xs ls)) /\
          lh_walk_fields k y r d (lh_indices (lh_spec (EL i vs))) ix (lh_row_values d ix) /\
          x IN lh_el k (lh_public_code k y r d vs (i,ix))
          ==> lh_run_args k op (APPEND (APPEND xs ls) (APPEND ix [x])) =
              ans xs ls ((i,ix),x))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;`n:num`;
    `r:num->num`;`cap:num`;`ps:lh_entry list`;`vs:lh_view list`;`v:lh_level`;`i:num`;
    `pair:lh_entry list#lh_term`;`ans:A list->A list->(num#A list)#A->A`] LH_PEER_CURRY) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "call")))] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let start = `\j:num. lh_star (k:num->A->bool)`
  and args = `APPEND (APPEND (xs:A list) ls) (APPEND ix [x])` in
  REMOVE_THEN "call" (MP_TAC o SPECL [args;list_mk_comb
    (`lh_row_values:(num->A)->A list->num->A`,[start;args])]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LH_PEER_TEL] THEN MATCH_MP_TAC LH_WALK_JOIN THEN
    EXISTS_TAC `lh_row_values (\j:num. lh_star (k:num->A->bool)) (APPEND xs ls)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[LH_STACK_APPEND] THEN
    REWRITE_TAC[GSYM (ASSUME `LENGTH (ls:A list) = lh_width vs`);
      REWRITE_RULE[LET_DEF; LET_END_DEF] LH_MAJOR_WALK] THEN
    MAP_EVERY EXISTS_TAC [`ix:A list`;`x:A`] THEN ASM_REWRITE_TAC[LH_STACK_APPEND];
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PEER_END_READ) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_WALK_STACK]]);;
