let LH_N2_PARALLEL = prove
 (`!es k:num->A->bool w y e m r cap g rho d u.
    lh_prepared e /\ lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders es /\ lh_n2 e m r cap g es /\ (!i. i < LENGTH g ==> d i = u i)
    ==> lh_parallel k w r d es y rho u es (\x. T) (\x. T)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_PARALLEL]; ALL_TAC] THEN
  REWRITE_TAC[LH_BINDERS; ALL; LH_N2] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBST_ALL_TAC(ASSUME `h = lh_assume a`) THEN
  SUBGOAL_THEN `lh_derives e m r cap (lh_ctx (APPEND (lh_ext g a) t))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
  REWRITE_TAC[LH_PARALLEL_CONS] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_CTX_INIT) THEN
    REWRITE_TAC[LH_EXT] THEN DISCH_THEN(MP_TAC o MATCH_MP LH_CTX_LAST) THEN STRIP_TAC THEN
    SUBGOAL_THEN `?l. lh_derives e m r cap (lh_eq g a a (lh_sort_tm l))`
      (X_CHOOSE_TAC `l:lh_level`) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_SCOPED; ALL] o MATCH_MP LH_EQ_SUPPORT) THEN
    TRANS_TAC EQ_TRANS `lh_eval (k:num->A->bool) y r d a` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `lh_reads (lh_vocab e) r a` ASSUME_TAC THENL
       [ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_KNOWN_EQ; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS];
        ASM_MESON_TAC[LH_EVAL_AGREE]];
      MATCH_MP_TAC LH_SCOPE_EVAL_AT THEN MAP_EVERY EXISTS_TAC [`m:num`;`LENGTH (g:lh_entry list)`] THEN
      ASM_REWRITE_TAC[]];
    GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`lh_ext g a`] THEN
    ASM_REWRITE_TAC[LH_BINDERS; LH_N2; LH_EXT; GSYM APPEND_ASSOC; APPEND; LENGTH_APPEND;
      LENGTH; ADD_CLAUSES] THEN INDUCT_TAC THEN ASM_SIMP_TAC[LH_PUSH; LT_SUC]]);;

let LH_PACK_INDICES = prove
 (`!k:num->A->bool w y e m r cap wide ps h rho xs d i.
    let es = lh_indices (EL i wide) in
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w y /\
    list_of_seq rho m = list_of_seq r m /\ lh_check_families e m r cap wide ps h /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ i < LENGTH wide
    ==> (?is. lh_class_path k y rho d es is) /\
        (!ix. lh_index_domain k w r d wide (i,ix) <=>
              ?u. lh_walk_fields k y rho d es ix u)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_CHECK_FAMILIES; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_header_ok e m r cap ps h (EL i wide)` MP_TAC THENL
   [ASM_MESON_TAC[MEM_EL]; REWRITE_TAC[LH_HEADER_OK; LET_DEF; LET_END_DEF; GSYM LH_N2] THEN STRIP_TAC] THEN
  let es = `lh_indices (EL i wide)` and g = `lh_pars (EL i wide)` in
  let data = [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`] in
  MP_TAC(ISPECL ([es;`k:num->A->bool`;`w:lh_symbol->A list->A`;`y:lh_symbol->A list->A`] @
    data @ [g;`rho:num->num`;`d:num->A`;`d:num->A`]) LH_N2_PARALLEL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_LIVE]; DISCH_THEN(LABEL_TAC "parallel")] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `lh_fits (k:num->A->bool) w r (lh_pars (EL i wide)) d` ASSUME_TAC THENL
     [MP_TAC(ISPECL [g;`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
       `[]:lh_entry list`;`\j:num. lh_star (k:num->A->bool)`;`xs:A list`;`d:num->A`] LH_WALK_FITS) THEN
      REWRITE_TAC[APPEND; LH_FITS_EMPTY] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_MESON_TAC[LH_ALIGN_WALK; LH_LIVE; LH_FITS_EMPTY]; ALL_TAC] THEN
    MP_TAC(ISPECL ([es;`k:num->A->bool`;`w:lh_symbol->A list->A`] @ data @ [g]) LH_N2_PATH) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[LH_LIVE]; DISCH_THEN(X_CHOOSE_TAC `is:num list`)] THEN
    EXISTS_TAC `is:num list` THEN REMOVE_THEN "parallel" (fun th ->
      MATCH_MP_TAC (MATCH_MP (REWRITE_RULE[IMP_CONJ] LH_PARALLEL_PATH) th)) THEN ASM_SIMP_TAC[];
    GEN_TAC THEN REMOVE_THEN "parallel" (fun th ->
      MP_TAC(SPECL [`ix:A list`;`T`] (MATCH_MP LH_PARALLEL_WALK th))) THEN
    ASM_REWRITE_TAC[LH_INDEX_DOMAIN; FST; SND] THEN MESON_TAC[LH_WALK_INDEX; LH_WALK_SEQUENCE]]);;

let LH_EXPAND_INDICES = prove
 (`!f e s p q names b. lh_expand_fam e s p q names f b
    ==> lh_indices f = lh_indices b`,
  MATCH_MP_TAC LH_FAM_INDUCT THEN REWRITE_TAC[LH_EXPAND_FAM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_INDICES]);;

let LH_PACK_COPY_CALL = prove
 (`!k:num->A->bool u y sigs m r cap ps us qs f rho d.
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) u y /\
    lh_k52 sigs m r cap ps us qs f /\ list_of_seq rho m = list_of_seq r m
    ==> lh_eval k y rho d (lh_call (lh_name f) us qs) =
        lh_eval k u r d (lh_call (lh_name f) us qs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`u:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;
    `sigs:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`ps:lh_entry list`;`us:lh_level list`;
    `qs:lh_term list`;`f:lh_family`;`rho:num->num`;`d:num->A`] LH_PACK_FIXED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_global (lh_name f) (MAP (lh_leval r) us) IN lh_vocab sigs` ASSUME_TAC THENL
   [REWRITE_TAC[LH_VOCAB; IN_ELIM_THM] THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`lh_name f`;`MAP (lh_leval r) us`] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [REWRITE_RULE[LET_DEF; LET_END_DEF; LH_PREFIX; LH_DECL; LH_INSTANCE_OK] LH_K52]) THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(u:lh_symbol->A list->A) (lh_global (lh_name f) (MAP (lh_leval r) us)) =
        y (lh_global (lh_name f) (MAP (lh_leval r) us))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_AGREES]; ASM_REWRITE_TAC[LH_RUN_CALL]]]);;

let LH_PACK_COORDINATE = prove
 (`!k:num->A->bool u y e m r cap fs ps h ks hits wide vs q roots bundles rho i.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) u y /\
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_fresh e (lh_names wide) /\ list_of_seq rho m = list_of_seq r m /\ i < LENGTH wide
    ==> i < LENGTH vs /\ lh_indices (lh_spec (EL i vs)) = lh_indices (EL i wide) /\
        !d ix. lh_public_code k y rho d vs (i,ix) = lh_public_code k u r d vs (i,ix)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PUBLIC_CODE; FST; SND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH (vs:lh_view list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_WIDE_ORDER; LENGTH_MAP]; ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `i < LENGTH (fs:lh_family list)` THENL
   [FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p ->
      STRIP_ASSUME_TAC(REWRITE_RULE[LH_ORIGINAL_VIEW] (MATCH_MP LH_ROOT_VIEW (CONJ th p))))) THEN
    ASM_REWRITE_TAC[LH_SPEC; LH_OWNER; LH_LEVELS; LH_FIXED_ARGS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LH_EXPAND_INDICES THEN ASM_MESON_TAC[LH_ROOT_MATCH];
      SUBGOAL_THEN `(u:lh_symbol->A list->A) (lh_global (lh_name (EL i fs)) (list_of_seq r m)) =
        y (lh_global (lh_name (EL i fs)) (list_of_seq r m))` ASSUME_TAC THENL
       [ASM_MESON_TAC[LH_AGREES; LH_ROOT_KEY];
        ASM_REWRITE_TAC[LH_RUN_CALL; LH_FORMAL_KEY; LH_VARS; GSYM MAP_REVERSE; MAP_LIST_OF_SEQ;
          o_DEF; LH_EVAL]]]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [NOT_LT]) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> FIRST_ASSUM(fun a ->
    ASSUME_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] (MATCH_MP LH_COPY_SPEC (CONJ th (CONJ p a))))))) THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`i:num`] LH_COPY_MATCH) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[LH_ADDRESS; PAIR_EQ] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_EXPAND_INDICES]; REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC] THEN
  MATCH_MP_TAC LH_PACK_COPY_CALL THEN MAP_EVERY EXISTS_TAC
   [`APPEND e (lh_permit r (lh_headers m fs))`;`m:num`;`cap:num`;`ps:lh_entry list`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[GSYM ALL_MEM; LET_DEF; LET_END_DEF] LH_EXPANSION]) THEN
  ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF; GSYM ALL_MEM] LH_COPY_GUARDS]);;
