(* Eliminate a header which is known only by its type, including one
   obtained by applying a previously published family to a new type. *)
let LH_APPLY_TELESCOPE = prove
 (`!es k:num->A->bool w e m r cap g z j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es /\
    (!d. lh_fits k w r (APPEND g es) d ==> lh_eval k w r d z IN lh_class k j)
    ==> !d xs u y. lh_fits k w r g d /\ lh_walk_fields k w r d es xs u /\
       y IN lh_el k (lh_eval k w r d (lh_close es z))
       ==> lh_run_args k y xs IN lh_el k (lh_eval k w r u z)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_WALK_FIELDS; LH_CLOSE; ITLIST] THEN MESON_TAC[LH_RUN_ARGS]; ALL_TAC] THEN
  REWRITE_TAC[LH_BINDERS; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`g:lh_entry list`;`a:lh_term`;`t:lh_entry list`] LH_N2_HEAD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `l:num`)) THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`lh_ext g a`;`z:lh_term`;`j:num`] in
  FIRST_X_ASSUM(MP_TAC o SPECL args) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_BINDERS] THEN REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND] THEN
    ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "tail")] THEN
  MP_TAC(ISPECL (`t:lh_entry list`::args) LH_FORM_CLOSE) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_BINDERS] THEN REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND] THEN
    ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `i:num`)] THEN
  REWRITE_TAC[LH_WALK_FIELDS; LH_ENTRY_INJ; LH_CLOSE; ITLIST; LH_BIND; LH_EVAL] THEN
  REWRITE_TAC[GSYM LH_CLOSE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_RUN_ARGS] THEN USE_THEN "tail" MATCH_MP_TAC THEN
  EXISTS_TAC `lh_push (x:A) d` THEN ASM_REWRITE_TAC[LH_FITS_EXT] THEN
  MATCH_MP_TAC LH_APP_IN THEN MAP_EVERY EXISTS_TAC
   [`l:num`;`i:num`;`lh_eval (k:num->A->bool) w r d a`] THEN
  ASM_REWRITE_TAC[LH_TYPED] THEN ASM_MESON_TAC[LH_FITS_EXT]);;

let LH_HEADER_MEMBER = prove
 (`!k:num->A->bool v e m r cap fs ps h i.
    lh_live k (APPEND e (lh_permit r (lh_headers m fs))) v /\
    lh_check_families e m r cap fs ps h /\ i < LENGTH fs ==>
    v (lh_global (lh_name (EL i fs)) (list_of_seq r m)) [] IN
      lh_el k (lh_eval k v r (\j. lh_star k) (lh_header (EL i fs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_form r cap (lh_derives e m r cap) [] (lh_header (EL i fs))` MP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_CHECK_FAMILIES; GSYM ALL_MEM; LH_HEADER_OK; LET_DEF; LET_END_DEF]) THEN
    ASM_MESON_TAC[MEM_EL]; REWRITE_TAC[LH_FORM; LH_TYPE_EQ] THEN STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_SCOPED; ALL; LENGTH] o MATCH_MP LH_EQ_SUPPORT) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`fs:lh_family list`;`lh_name (EL i fs)`;`lh_header (EL i fs)`;`r:num->num`]
    LH_SIGS_IN_SCOPE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_HEADERS; MEM_MAP] THEN EXISTS_TAC `EL i (fs:lh_family list)` THEN
    ASM_SIMP_TAC[MEM_EL];
    ASM_SIMP_TAC[LH_MEETS; LH_KEY_EVAL] THEN MESON_TAC[]]);;
