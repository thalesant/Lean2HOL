(* Re-evaluate an old domain under a table containing private heads. *)
let LH_LIVE_AGREE = prove
 (`!k:num->A->bool w e v. lh_live k e w /\ lh_agrees (lh_vocab e) w v ==> lh_live k e v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_LIVE] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_LIVE]; ALL_TAC] THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`e:lh_item list`;`w:lh_symbol->A list->A`;`m:num`;
    `r:num->num`;`cap:num`] LH_LIVE_SIGNATURE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_SIGNATURE_REALIZATION THEN
  EXISTS_TAC `CONS (lh_use_req (lh_vocab e) e m cap) (lh_manifest e)` THEN
  ASM_REWRITE_TAC[LH_SIGNATURE; GSYM ALL_MEM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_SIGNATURE; GSYM ALL_MEM]) THEN ASM_MESON_TAC[LH_MEETS_AGREE]);;

let LH_WALK_AGREE = prove
 (`!zs k:num->A->bool w e v m r cap g d ys u.
    lh_prepared e /\ lh_agrees (lh_vocab e) w v /\ lh_derives e m r cap (lh_ctx (APPEND g zs)) /\
    lh_walk_fields k w r d zs ys u ==> lh_walk_fields k v r d zs ys u`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WALK_FIELDS] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBST_ALL_TAC(ASSUME `h = lh_assume a`) THEN
  SUBGOAL_THEN `lh_derives e m r cap (lh_ctx (APPEND (lh_ext g a) t))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:lh_term`;`x:A`;`xs:A list`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `lh_reads (lh_vocab e) r a` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_CTX_INIT) THEN
    REWRITE_TAC[LH_EXT] THEN DISCH_THEN(MP_TAC o MATCH_MP LH_CTX_LAST) THEN
    SUBGOAL_THEN `lh_known e r (lh_derives e m r cap)` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS];
      ASM_MESON_TAC[LH_KNOWN_EQ]];
    ASM_MESON_TAC[LH_EVAL_AGREE]]);;

let LH_PARAMS_AGREE = prove
 (`!k:num->A->bool w e v m r cap ps xs d.
    lh_prepared e /\ lh_agrees (lh_vocab e) w v /\ lh_derives e m r cap (lh_ctx ps) /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d
    ==> lh_fits k v r ps d /\ MAP (lh_eval k v r d) (lh_vars (LENGTH ps) 0) = xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_walk_fields (k:num->A->bool) v r (\j. lh_star k) ps xs d` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_WALK_AGREE THEN
    MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`cap:num`;`[]:lh_entry list`] THEN
    ASM_REWRITE_TAC[APPEND]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ps:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;`r:num->num`;
      `[]:lh_entry list`;`\j:num. lh_star (k:num->A->bool)`;`xs:A list`;`d:num->A`] LH_WALK_FITS) THEN
    ASM_REWRITE_TAC[APPEND; LH_FITS_EMPTY];
    REWRITE_TAC[LH_VARS; GSYM MAP_REVERSE; MAP_LIST_OF_SEQ; o_DEF; ADD_CLAUSES; LH_EVAL; ETA_AX] THEN
    ASM_MESON_TAC[LH_WALK_SEQUENCE]]);;

let LH_INDEX_RETURN = prove
 (`!k:num->A->bool w e v m r cap fs ps h d q.
    lh_prepared e /\ lh_agrees (lh_vocab e) w v /\ lh_check_families e m r cap fs ps h /\
    lh_index_domain k v r d fs q ==> lh_index_domain k w r d fs q`,
  REWRITE_TAC[LH_INDEX_DOMAIN] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `u:num->A` o MATCH_MP LH_WALK_INDEX) THEN
  SUBGOAL_THEN `lh_walk_fields (k:num->A->bool) w r d (lh_indices (EL (FST q) fs)) (SND q) u`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LH_WALK_AGREE THEN
    MAP_EVERY EXISTS_TAC [`v:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`cap:num`;
      `lh_pars (EL (FST (q:num#A list)) fs)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[LH_AGREES];
      ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF; LH_N2; APPEND] LH_HEADER_FACTS]];
    ASM_MESON_TAC[LH_WALK_SEQUENCE]]);;
