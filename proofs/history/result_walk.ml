(* A checked saturated result supplies the original owner telescope.
   The actual arguments are evaluated in the extended table. *)
let LH_PREFIX_SUPPLIES = prove
 (`!k:num->A->bool w e m r cap g d c us xs t.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    lh_prefix e m r cap (lh_derives e m r cap) g c us xs t
    ==> lh_supplied_prefix k w e m r cap d c us xs t`,
  REWRITE_TAC[LH_PREFIX; LH_SUPPLIED_PREFIX; LH_REALIZATION; LH_MEETS; LH_STABLE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:lh_symbol->A list->A`) THEN
  REWRITE_TAC[LH_AGREES_REFL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?q. lh_premises (k:num->A->bool) w r q (lh_derives e m r cap)`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LH_PREMISES] THEN
    ASM_MESON_TAC[REWRITE_RULE[SUBSET; IN] LH_DERIVATION_SOUND];
    ASM_MESON_TAC[LH_SPINE_VALUES]]);;

let LH_ROOT_DECL = prove
 (`!e m fs f b j r cap us a.
    lh_fresh e (lh_names fs) /\ MEM f fs /\
    lh_decl (APPEND e (lh_permit b (lh_headers m fs))) j r cap (lh_name f) us a
    ==> a = lh_inst (lh_actuals us) (lh_header f)`,
  REWRITE_TAC[LH_DECL; MEM_APPEND; LH_PERMIT; LH_GRANT_ITEM; LH_HEADERS;
    MEM_MAP; distinctness "lh_item"; injectivity "lh_item"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_FRESH; LH_NAMES; MEM_APPEND; MEM_MAP]) THEN
    ASM_MESON_TAC[];
    SUBGOAL_THEN `f = x:lh_family` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[LH_FAMILY_BY_NAME]; ASM_REWRITE_TAC[]]]);;

let LH_CUT_WALK = prove
 (`!ps k:num->A->bool w r d xs ds ys u.
    LENGTH xs = LENGTH ps /\
    lh_walk_fields k w r d (APPEND ps ds) (APPEND xs ys) u
    ==> ?p. lh_walk_fields k w r d ps xs p /\ lh_walk_fields k w r p ds ys u`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LENGTH_EQ_NIL; LENGTH_EQ_CONS;
    APPEND; LH_WALK_FIELDS] THEN REPEAT GEN_TAC THENL
   [GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[APPEND] THEN MESON_TAC[];
    GEN_REWRITE_TAC I [IMP_CONJ] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `xs':A list`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    REWRITE_TAC[APPEND; CONS_11] THEN CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
      `r:num->num`;`lh_push (a:A) d`;`xs':A list`;`ds:lh_entry list`;`ys:A list`;
      `u:num->A`]) THEN ASM_REWRITE_TAC[LH_ENTRY_INJ] THEN CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
    ASM_REWRITE_TAC[]]);;

let LH_OWNER_ARGUMENTS = prove
 (`!k:num->A->bool w v e r b cap ps h f d us xs js t.
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w v /\
    lh_header_ok e (LENGTH us) b cap ps h f /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH js = LENGTH (lh_indices f) /\
    lh_supplied k v r d (lh_inst (lh_actuals us) (lh_header f)) (APPEND xs js) t
    ==> ?u. lh_walk_fields k w b (\i. lh_star k) ps (MAP (lh_eval k v r d) xs) u /\
             lh_index_spine k (lh_eval k w b) u (lh_indices f) (MAP (lh_eval k v r d) js)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_prepared e /\
    lh_realization (k:num->A->bool) w e (LENGTH (us:lh_level list)) b cap`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_LIVE]; ALL_TAC] THEN
  FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
    STRIP_ASSUME_TAC(MATCH_MP LH_OWNER_SCOPE (CONJ a b)))) THEN
  MP_TAC(ISPECL [`APPEND (lh_pars f) (lh_indices f)`;`k:num->A->bool`;
    `v:lh_symbol->A list->A`;`w:lh_symbol->A list->A`;`r:num->num`;`b:num->num`;
    `d:num->A`;`\i:num. lh_star (k:num->A->bool)`;`us:lh_level list`;`lh_vocab e`;
    `lh_sort_tm (lh_height f)`;`APPEND xs js:lh_term list`;`t:lh_term`] LH_SUPPLIED_WALK) THEN
  REWRITE_TAC[LH_CLOSE; ITLIST_APPEND; GSYM LH_HEADER] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_HEADER; LH_CLOSE]) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; MAP_APPEND] THEN
  REWRITE_TAC[LH_BINDERS; ALL_APPEND] THEN ASM_REWRITE_TAC[GSYM LH_BINDERS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`lh_pars f`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `b:num->num`;`\i:num. lh_star (k:num->A->bool)`;
    `MAP (lh_eval (k:num->A->bool) v r d) xs`;`lh_indices f`;
    `MAP (lh_eval (k:num->A->bool) v r d) js`;`y:num->A`] LH_CUT_WALK) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN STRIP_TAC THEN
  EXISTS_TAC `p:num->A` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`ps:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
      `e:lh_item list`;`LENGTH (us:lh_level list)`;`b:num->num`;`cap:num`;
      `[]:lh_entry list`;`lh_pars f`;`\i:num. lh_star (k:num->A->bool)`;
      `MAP (lh_eval (k:num->A->bool) v r d) xs`;`p:num->A`] LH_ALIGN_WALK) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HEADER_OK]) THEN
    ASM_REWRITE_TAC[LH_FITS_EMPTY];
    ASM_MESON_TAC[LH_WALK_SEQUENCE]]);;

let LH_RESULT_WALK = prove
 (`!k:num->A->bool w v e m r cap fs ps h f g d qs js t.
    let env = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v env m r cap /\ lh_check_families e m r cap fs ps h /\
    MEM f fs /\ lh_fits k v r g d /\
    LENGTH qs = LENGTH (lh_pars f) /\ LENGTH js = LENGTH (lh_indices f) /\
    lh_prefix env m r cap (lh_derives env m r cap) g (lh_name f) (lh_formals m)
       (APPEND qs js) t
    ==> ?u. lh_walk_fields k w r (\i. lh_star k) ps (MAP (lh_eval k v r d) qs) u /\
             lh_index_spine k (lh_eval k w r) u (lh_indices f) (MAP (lh_eval k v r d) js)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `env = APPEND e (lh_permit r (lh_headers m fs))` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`env:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`g:lh_entry list`;`d:num->A`;
    `lh_name f`;`lh_formals m`;`APPEND qs js:lh_term list`;`t:lh_term`] LH_PREFIX_SUPPLIES) THEN
  ASM_REWRITE_TAC[LH_SUPPLIED_PREFIX] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]) THEN
  SUBGOAL_THEN `a = lh_inst (lh_actuals (lh_formals m)) (lh_header f)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC LH_ROOT_DECL THEN MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;
      `fs:lh_family list`;`r:num->num`;`m:num`;`r:num->num`;`cap:num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LH_OWNER_ARGUMENTS THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`cap:num`;`h:lh_level`;
    `lh_formals m`;`t:lh_term`] THEN
  ASM_SIMP_TAC[LH_FORMAL_KEY; REWRITE_CONV[LH_FORMALS; LENGTH_LIST_OF_SEQ]
    `LENGTH (lh_formals m)`]);;
