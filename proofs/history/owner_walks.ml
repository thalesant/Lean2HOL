(* All siblings and all private components use the same walk. *)
let LH_WALK_FUNCTIONAL = prove
 (`!ps k:num->A->bool v r d xs u y.
    lh_walk_fields k v r d ps xs u /\ lh_walk_fields k v r d ps xs y ==> u = y`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WALK_FIELDS] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[]; FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`v:lh_symbol->A list->A`;`r:num->num`;
      `lh_push (x:A) d`;`xs':A list`] THEN ASM_MESON_TAC[CONS_11]]);;

let LH_CHECKED_WALK = prove
 (`!k:num->A->bool v e m b cap fs ps h xs u.
    oc_sizes k /\ lh_live k e v /\ lh_check_families e m b cap fs ps h /\
    lh_walk_fields k v b (\j. lh_star k) ps xs u
    ==> !f. MEM f fs ==> lh_walk_fields k v b (\j. lh_star k) (lh_pars f) xs u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ps:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`b:num->num`;`cap:num`;`[]:lh_entry list`;
    `lh_pars f`;`\j:num. lh_star (k:num->A->bool)`;`xs:A list`;`u:num->A`] LH_ALIGN_WALK) THEN
  ASM_REWRITE_TAC[LH_FITS_EMPTY] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CHECK_FAMILIES; GSYM ALL_MEM]) THEN
  ASM_MESON_TAC[LH_LIVE; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HEADER_OK]);;

let LH_OWNER_WALKS = prove
 (`!k:num->A->bool w v e old m r cap g us qs d b bound fs ps h.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!f. MEM f fs ==> lh_k52 e m r cap g us qs f) /\
    (!f x. MEM f fs /\ lh_decl e m r cap (lh_name f) us x ==>
           x = lh_inst (lh_actuals us) (lh_header f)) /\
    lh_live k old v /\ lh_agrees (lh_vocab old) v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    lh_check_families old (LENGTH us) b bound fs ps h
    ==> ?u. lh_walk_fields k v b (\j. lh_star k) ps (MAP (lh_eval k w r d) qs) u /\
          (!i. i < LENGTH qs ==> lh_eval k w r d (lh_feed lh_var qs i) = u i) /\
          (!f js. MEM f fs ==>
             (lh_index_spine k (lh_eval k w r) d (lh_indices (lh_special g us qs f)) js <=>
              lh_index_spine k (lh_eval k v b) u (lh_indices f) js))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]) THEN
  SUBGOAL_THEN `!f. MEM f fs ==>
         ?u. lh_walk_fields (k:num->A->bool) v b (\j. lh_star k) ps (MAP (lh_eval k w r d) qs) u /\
          (!i. i < LENGTH qs ==> lh_eval k w r d (lh_feed lh_var qs i) = u i) /\
          (!js. lh_index_spine k (lh_eval k w r) d (lh_indices (lh_special g us qs f)) js <=>
                lh_index_spine k (lh_eval k v b) u (lh_indices f) js)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_K52_WALK THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`old:lh_item list`;`m:num`;`cap:num`;`bound:num`;`h:lh_level`] THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (HD fs) (fs:lh_family list)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `fs:lh_family list` list_CASES) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[HD; MEM]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `MEM (HD fs) (fs:lh_family list)`)) THEN
  STRIP_TAC THEN EXISTS_TAC `u:num->A` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`f:lh_family`;`js:A list`] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `MEM (f:lh_family) fs`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `u:num->A = u'` SUBST1_TAC THENL
   [ASM_MESON_TAC[LH_WALK_FUNCTIONAL]; ASM_REWRITE_TAC[]]);;
