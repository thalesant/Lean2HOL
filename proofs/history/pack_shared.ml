(* Switch both the table and the numerical assignment at a checked
   telescope. The intermediate interpretation uses the base levels. *)
let LH_PACK_TELESCOPE = prove
 (`!k:num->A->bool w y e m r cap g es z a rho d u.
    lh_prepared e /\ lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders es /\ lh_has (lh_derives e m r cap) g (lh_close es z) a /\
    (!i. i < LENGTH g ==> d i = u i)
    ==> lh_parallel k w r d es y rho u es (\x. []:A list) (\x. [])`,
  REWRITE_TAC[LH_HAS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_SCOPED; ALL] o MATCH_MP LH_EQ_SUPPORT) THEN
  MATCH_MP_TAC LH_PARALLEL_TRANS THEN
  MAP_EVERY EXISTS_TAC [`y:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;`es:lh_entry list`;
    `\x:num->A. []:A list`] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`es:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
      `y:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;`lh_vocab e`;`z:lh_term`;
      `[]:lh_term list`] LH_CLOSE_PARALLEL) THEN
    ASM_REWRITE_TAC[LH_APPS; MAP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_KNOWN_EQ; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS];
    MP_TAC(ISPECL [`es:lh_entry list`;`k:num->A->bool`;`y:lh_symbol->A list->A`;
      `r:num->num`;`rho:num->num`;`d:num->A`;`u:num->A`;`m:num`;`LENGTH (g:lh_entry list)`;
      `z:lh_term`;`[]:lh_term list`] LH_SCOPE_PARALLEL) THEN
    ASM_REWRITE_TAC[LH_APPS; MAP]]);;

let LH_PACK_PARAMETERS = prove
 (`!k:num->A->bool w y e m r cap fs h rho d xs p.
    let ps = lh_pars (HD fs) in
    lh_prepared e /\ lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_check_families e m r cap fs ps h
    ==> (lh_walk_fields k y rho d ps xs p <=> lh_walk_fields k w r d ps xs p)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_CHECK_FAMILIES; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_header_ok e m r cap (lh_pars (HD fs)) h (HD fs)` MP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN MP_TAC(ISPEC `fs:lh_family list` list_CASES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[MEM; HD]; ALL_TAC] THEN
  REWRITE_TAC[LH_HEADER_OK; LET_DEF; LET_END_DEF; LH_FORM; LH_TYPE_EQ; LH_HEADER] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`[]:lh_entry list`;`lh_pars (HD fs)`;
    `lh_close (lh_indices (HD fs)) (lh_sort_tm (lh_height (HD fs)))`;`lh_sort_tm u`;
    `rho:num->num`;`d:num->A`;`d:num->A`] LH_PACK_TELESCOPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LH_HAS]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`xs:A list`;`[]:A list`] (MATCH_MP LH_PARALLEL_WALK th))) THEN
  REWRITE_TAC[] THEN MESON_TAC[LH_WALK_STACK]);;

let LH_PACK_SHARED = prove
 (`!k:num->A->bool w y e out exp m n r rho cap fs h wide vs v peers tys rows i.
    let ps = lh_pars (HD fs) in
    let p = lh_derives out n rho cap and sh = lh_shared ps vs v in
    let maj = lh_major_tel (EL i vs) (lh_width vs) and pair = EL i tys in
    oc_sizes k /\ lh_live k out y /\ lh_prepared e /\ lh_agrees (lh_vocab e) w y /\
    list_of_seq rho m = list_of_seq r m /\ lh_check_families e m r cap fs ps h /\
    lh_pack_ok out exp m rho cap ps h wide vs (lh_peers n v peers tys rows) /\ i < LENGTH vs
    ==> ?ds ts. FST pair = APPEND ds ts /\ lh_align rho cap p [] sh ds /\
      lh_align rho cap p sh maj ts /\ LENGTH ds = LENGTH sh /\
      !u. lh_fits k y rho ds u ==>
      let args = REVERSE (list_of_seq u (LENGTH ds)) and q = \i. lh_star k in
      ?xs ls d. args = APPEND xs ls /\ LENGTH xs = LENGTH ps /\
      lh_walk_fields k w r q ps xs d /\ d = lh_row_values q xs /\
      lh_fits k y rho sh (lh_row_values d ls) /\
      (!j. j < LENGTH sh ==> lh_row_values d ls j = u j) /\ LENGTH ls = lh_width vs /\
    (!i. i < LENGTH vs ==>
       ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
           EL i ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_motive vs v i))) /\
    (!j. j < LENGTH (lh_rows vs) ==>
       ?p. LENGTH p = LENGTH vs + j /\
           (!h. h < LENGTH vs + j ==> EL h p = EL h ls) /\
           EL (LENGTH vs + j) ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_method vs j)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`out:lh_item list`;
    `exp:lh_item list`;`m:num`;`n:num`;`rho:num->num`;`cap:num`;`lh_pars (HD fs)`;
    `h:lh_level`;`wide:lh_family list`;`vs:lh_view list`;`v:lh_level`;`peers:num list`;
    `tys:(lh_entry list#lh_term)list`;`rows:(num#num#num#lh_shape list#lh_term)list`;
    `i:num`] LH_STORED_SHARED) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ds:lh_entry list`;`ts:lh_entry list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `lh_fits (k:num->A->bool) y rho ds u`) o SPEC `u:num->A`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP LH_SHARED_ARGUMENTS) STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`xs:A list`;`ls:A list`;`d:num->A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;
      `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`h:lh_level`;
      `rho:num->num`;`\i:num. lh_star (k:num->A->bool)`;`xs:A list`;`d:num->A`] LH_PACK_PARAMETERS) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF];
    ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;
