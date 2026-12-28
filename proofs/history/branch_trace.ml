(* Read the checked input trace at a numbered field. Relate the compact
   assignment to the full assignment at exactly that position. *)
let LH_BRANCH_CONTEXT = prove
 (`!zs k:num->A->bool w e m r cap q fs ps h g c u own js ss slots rs d ys endd
          shape n z i ds ts.
    lh_binders g /\ lh_fits k w r g d /\ lh_walk_fields k w r d zs ys endd /\
    lh_field_trace e m r cap (lh_derives e m r cap) q fs ps h g c u own js zs ss slots rs /\
    lh_match_given k slots shape ys /\
    lh_branch_at k (d o u) slots shape n z i ds ts
    ==> n < LENGTH zs /\ ?g' c' u' f bs is.
         EL n zs = lh_assume f /\ EL n ss = lh_child i bs is /\ lh_binders g' /\
         lh_fits k w r g' (lh_before_field d ys n) /\
         (oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r c (d o u)
          ==> lh_fits k w r c' z) /\
         z = lh_before_field d ys n o u' /\
         lh_input_trace e m r cap (lh_derives e m r cap) q fs ps h g' c' u' f bs i is ds ts`,
  let next c u shape = FIRST_X_ASSUM(MP_TAC o SPECL
    [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`r:num->num`;
     `cap:num`;`q:lh_goal->bool`;`fs:lh_family list`;`ps:lh_entry list`;`h':lh_level`;
     `lh_ext g a'`;c;u;`own:num`;`js:lh_term list`;`rest:lh_shape list`;`tail:lh_slot list`;
     `rs:lh_term list`;`lh_push (x:A) d`;`xs:A list`;`endd:num->A`;shape;
     `p:num`;`z:num->A`;`i:num`;`ds:lh_term list`;`ts:lh_term list`]) in
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FIELD_TRACE; LH_WALK_FIELDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_BRANCH_AT]; ALL_TAC; ALL_TAC] THEN
  (SUBGOAL_THEN `a:lh_term = a'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[LH_ENTRY_INJ]; ALL_TAC]) THEN
  (SUBGOAL_THEN `lh_binders (lh_ext g a')` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_BINDERS]) THEN
    REWRITE_TAC[LH_BINDERS; LH_EXT; ALL_APPEND; ALL] THEN MESON_TAC[]; ALL_TAC]) THEN
  UNDISCH_TAC `lh_match_given (k:num->A->bool) slots shape ys` THEN
  UNDISCH_TAC `lh_branch_at (k:num->A->bool) ((d:num->A) o u) slots shape n z i ds ts` THEN
  ASM_REWRITE_TAC[LH_MATCH_GIVEN; LH_BRANCH_AT; LH_SLOT_CASE; HD; TL; NOT_CONS_NIL] THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH; EL; HD; TL; LT_SUC; LT_0; LH_BEFORE_FIELD] THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`g:lh_entry list`;`c:lh_entry list`;`u:num->num`;`a':lh_term`;
      `bs:lh_entry list`;`us:lh_term list`] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THENL
   [next `lh_ext c b` `lh_rup u` `SND (lh_unpair (k:num->A->bool) shape)`;
    next `c:lh_entry list` `SUC o (u:num->num)` `shape:A`] THEN
  ASM_REWRITE_TAC[LH_FITS_EXT; LH_SKIP_CHILD; LH_TRACE_PUSH] THEN
  SUBGOAL_THEN `oc_sizes (k:num->A->bool) /\ lh_realization k w e m r cap ==>
      FST (lh_unpair k shape) IN lh_el k (lh_eval k w r ((d:num->A) o u) b)` ASSUME_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `m:num`;`r:num->num`;`cap:num`;`q:lh_goal->bool`;`h':lh_level`;`g:lh_entry list`;
      `c:lh_entry list`;`u:num->num`;`a':lh_term`;`b:lh_term`;`d:num->A`] LH_DOMAIN_VALUE) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`g':lh_entry list`;`c':lh_entry list`;
      `u':num->num`;`f:lh_term`;`bs':lh_entry list`;`is:lh_term list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* Keep the earlier interface as a projection for the marked-row proof. *)
let LH_BRANCH_TRACE = prove
 (`!zs k:num->A->bool w e m r cap q fs ps h g c u own js ss slots rs d ys endd
          shape n z i ds ts.
    lh_binders g /\ lh_fits k w r g d /\ lh_walk_fields k w r d zs ys endd /\
    lh_field_trace e m r cap (lh_derives e m r cap) q fs ps h g c u own js zs ss slots rs /\
    lh_match_given k slots shape ys /\
    lh_branch_at k (d o u) slots shape n z i ds ts
    ==> n < LENGTH zs /\ ?g' c' u' f bs is.
         EL n zs = lh_assume f /\ lh_binders g' /\
         lh_fits k w r g' (lh_before_field d ys n) /\
         z = lh_before_field d ys n o u' /\
         lh_input_trace e m r cap (lh_derives e m r cap) q fs ps h g' c' u' f bs i is ds ts`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_BRANCH_CONTEXT) THEN MESON_TAC[]);;
