let LH_WALK_LAST = prove
 (`!k:num->A->bool y r d es a zs u.
    lh_walk_fields k y r d (lh_ext es a) zs u <=>
      ?ix x. zs = APPEND ix [x] /\ u = lh_row_values d zs /\
        lh_walk_fields k y r d es ix (lh_row_values d ix) /\
        x IN lh_el k (lh_eval k y r (lh_row_values d ix) a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_EXT] THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT2(MATCH_MP LH_WALK_STACK th)) THEN
      STRIP_ASSUME_TAC(MATCH_MP LH_WALK_CUT th)) THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> vfree_in `a:lh_term` (concl th))) THEN
    REWRITE_TAC[LH_WALK_FIELDS; LH_ENTRY_INJ] THEN STRIP_TAC THEN
    SUBST_ALL_TAC(CONJUNCT2(MATCH_MP LH_WALK_STACK
      (ASSUME `lh_walk_fields (k:num->A->bool) y r d es ys p`))) THEN
    MAP_EVERY EXISTS_TAC [`ys:A list`;`x:A`] THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_WALK_JOIN THEN
    EXISTS_TAC `lh_row_values (d:num->A) ix` THEN
    ASM_REWRITE_TAC[LH_WALK_FIELDS; LH_ENTRY_INJ; LH_STACK_APPEND; LH_STACK_CONS] THEN
    MAP_EVERY EXISTS_TAC [`a:lh_term`;`x:A`;`[]:A list`] THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; LH_ROW_VALUES; LENGTH; LT; SUB_0]]);;

let LH_MAJOR_WALK = prove
 (`!k:num->A->bool y r vs i d ls zs u.
    let a = EL i vs and p = lh_row_values d ls in
    lh_walk_fields k y r p (lh_major_tel a (LENGTH ls)) zs u <=>
    ?ix x. zs = APPEND ix [x] /\ u = lh_row_values p zs /\
       lh_walk_fields k y r d (lh_indices (lh_spec a)) ix (lh_row_values d ix) /\
       x IN lh_el k (lh_public_code k y r d vs (i,ix))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_MAJOR_TEL; LH_WALK_LAST; LH_WALK_TREN; LH_STACK_SHIFT] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC (TAUT `(c ==> (x <=> y)) ==> (a /\ b /\ c /\ x <=> a /\ b /\ c /\ y)`) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_WALK_STACK) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `vs:lh_view list`;`i:num`;`ls:A list`;`ix:A list`] LH_MAJOR_CODE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let LH_PEER_BINDERS = prove
 (`!es r cap p g ds. lh_align r cap p g es ds ==> lh_binders es`,
  REWRITE_TAC[LH_BINDERS] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ALIGN; ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_PEER_ARGUMENTS = prove
 (`!k:num->A->bool y r ps vs v i args u.
    let d = \i. lh_star k in
    lh_walk_fields k y r d (lh_peer_tel ps vs v i) args u ==>
    ?xs ls ix x. args = APPEND (APPEND xs ls) (APPEND ix [x]) /\
      LENGTH xs = LENGTH ps /\ LENGTH ls = lh_width vs /\
      LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs))) /\
      lh_walk_fields k y r d (lh_shared ps vs v) (APPEND xs ls)
        (lh_row_values d (APPEND xs ls)) /\
      lh_walk_fields k y r (lh_row_values d xs) (lh_indices (lh_spec (EL i vs)))
        ix (lh_row_values (lh_row_values d xs) ix) /\
      x IN lh_el k (lh_public_code k y r (lh_row_values d xs) vs (i,ix))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PEER_TEL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_WALK_CUT) THEN
  DISCH_THEN(X_CHOOSE_THEN `as0:A list` (X_CHOOSE_THEN `zs:A list`
    (X_CHOOSE_THEN `p:num->A` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(fun th ->
    let sh = REWRITE_RULE[LH_SHARED] th in
    STRIP_ASSUME_TAC(MATCH_MP LH_WALK_CUT sh)) THEN
  FIRST_ASSUM(fun th -> STRIP_ASSUME_TAC(MATCH_MP
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SHARED_ENTRIES) th)) THEN
  FIRST_ASSUM(fun th -> if vfree_in `ps:lh_entry list` (concl th) then
    STRIP_ASSUME_TAC(MATCH_MP LH_WALK_STACK th) else failwith "parameters") THEN
  UNDISCH_TAC `lh_walk_fields (k:num->A->bool) y r p (lh_major_tel (EL i vs) (lh_width vs)) zs u` THEN
  REWRITE_TAC[GSYM (ASSUME `LENGTH (zs':A list) = lh_width vs`);
    ASSUME `p = lh_row_values p' (zs':A list)`;
    REWRITE_RULE[LET_DEF; LET_END_DEF] LH_MAJOR_WALK] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ys:A list`;`zs':A list`;`ix:A list`;`x:A`] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_WALK_STACK) THEN
  UNDISCH_TAC `lh_walk_fields (k:num->A->bool) y r (\i. lh_star k) (lh_shared ps vs v) as0 p` THEN
  ASM_REWRITE_TAC[LH_STACK_APPEND] THEN ASM_MESON_TAC[]);;
