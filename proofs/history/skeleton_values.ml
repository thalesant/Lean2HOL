(* The stored installation already carries the support needed for
   the export at the concrete level tuple. *)
let LH_KEPT_EXPORT = prove
 (`!k:num->A->bool y public f j ns n a r.
    let c = lh_cname (EL j (lh_ctors f)) in
    lh_keeps_ctor k y public f j /\ MEM (lh_sig c n a) public /\
    MEM (lh_checked c ns) public
    ==> lh_meets k y r (lh_value_req c ns a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_KEEPS_CTOR] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ns:num list`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `MEM (lh_sig (lh_cname (EL j (lh_ctors f))) n a) public` THEN
  ASM_REWRITE_TAC[LH_CNAME] THEN DISCH_TAC THEN
  SUBGOAL_THEN `a = lh_con_type m f (lh_con c qs ds js)` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_CLOSE; ITLIST_APPEND; LH_RESULT_TERM] o
    MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_ACCESS)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  let typ = `lh_con_type m f (lh_con c qs ds js)` in
  let env = `lh_vocab (APPEND e (lh_permit b (lh_headers m fs)))` in
  SUBGOAL_THEN `lh_scope 0 (lh_con_type m f (lh_con c qs ds js)) /\
    lh_uscope m (lh_con_type m f (lh_con c qs ds js)) /\
    lh_reads (lh_vocab (APPEND e (lh_permit b (lh_headers m fs)))) b
      (lh_con_type m f (lh_con c qs ds js))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LH_CON_TYPE; LH_CON_TAIL; LH_CLOSE] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[LH_MEETS] THEN X_GEN_TAC `d:num->A` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`b:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;
    `h:lh_level`;`f:lh_family`;`j:num`;`c:num`;`qs:lh_entry list`;`ds:lh_entry list`;
    `js:lh_term list`] (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CONSTRUCTOR_TERMINAL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_LIVE];
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2)] THEN
  MP_TAC(ISPECL [typ;`k:num->A->bool`;`v:lh_symbol->A list->A`;`b:num->num`;
    `\i:num. lh_star (k:num->A->bool)`;`d:num->A`] LH_EVAL_CLOSED) THEN
  MP_TAC(ISPECL [typ;env;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`b:num->num`] LH_EVAL_AGREE) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`b:num->num`;
    `d:num->A`;`m:num`;typ] LH_KEY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let LH_SKELETON_KEYS = prove
 (`!e m b fs vs.
    let out = APPEND e (lh_permit b (lh_skeleton m fs vs)) in
    lh_indexed e /\ lh_fresh e (lh_names fs)
    ==> lh_indexed out /\ lh_same_keys e out /\
        (!op c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e) /\
        (!n l us peers rows. MEM (lh_group n l us peers rows) out ==>
                             MEM (lh_group n l us peers rows) e) /\
        (!f. lh_listed out f <=> lh_listed e f \/ MEM f fs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_INDEX_APPEND THEN ASM_REWRITE_TAC[LH_PERMIT] THEN
    MATCH_MP_TAC LH_INDEX_APPEND THEN REWRITE_TAC[LH_SKELETON_INDEX] THEN REWRITE_TAC[ LH_GRANT_ITEM;
      LH_INDEXED; distinctness "lh_item"] THEN MESON_TAC[];
    MP_TAC(SPECL [`e:lh_item list`;`m:num`;`fs:lh_family list`;`vs:lh_view list`]
      LH_SKELETON_FRESH) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LH_SAME_KEYS; LH_FRESH_BATCH; LH_FRESH_ONE; LH_NAMED; LH_PERMIT;
      MEM_APPEND; LH_GRANT_ITEM; injectivity "lh_item"; distinctness "lh_item"] THEN MESON_TAC[];
    REWRITE_TAC[LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM; LH_SKELETON_ITEMS; distinctness "lh_item"];
    REWRITE_TAC[LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM; LH_SKELETON_ITEMS; distinctness "lh_item"];
    REWRITE_TAC[LH_LISTED; LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM; LH_SKELETON_ITEMS;
      distinctness "lh_item"; injectivity "lh_item"] THEN MESON_TAC[]]);;

let LH_SKELETON_EXPORT = prove
 (`!e m b fs vs j.
    lh_bound_names e /\ lh_fresh e (lh_names fs) /\
    lh_export (APPEND e (lh_permit b (lh_skeleton m fs vs))) j /\ ~lh_export e j
    ==> ?c a. MEM (lh_sig c m a) (lh_skeleton m fs vs) /\
              j = lh_value_req c (list_of_seq b m) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`fs:lh_family list`;`vs:lh_view list`]
      LH_SKELETON_FRESH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_FRESH_BATCH]) THEN
  ABBREV_TAC `sigs = APPEND (lh_headers m fs) (lh_con_sigs m fs)` THEN
  SUBGOAL_THEN `!c n t. MEM (lh_sig c n t) sigs <=>
                   MEM (lh_sig c n t) (lh_skeleton m fs vs)` ASSUME_TAC THENL
   [EXPAND_TAC "sigs" THEN REWRITE_TAC[LH_SKELETON; MEM_APPEND; MEM; distinctness "lh_item"];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c n t. MEM (lh_sig c n t) sigs ==> n = m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LH_SKELETON_ITEMS; distinctness "lh_item"; injectivity "lh_item"] THEN
    MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:lh_item list`;`sigs:lh_item list`;`b:num->num`;`j:lh_request`] LH_ONLY_EXPORT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[LH_ONLY_SIGS] THEN
      SUBGOAL_THEN `!z. MEM z sigs ==> ?c n t. z = lh_sig c n t` MP_TAC THENL
       [EXPAND_TAC "sigs" THEN REWRITE_TAC[MEM_APPEND; LH_HEADERS; LH_CON_SIGS; LH_MEM_FLAT; MEM_MAP] THEN
        MESON_TAC[]; ASM_MESON_TAC[]];
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[];
      UNDISCH_TAC `lh_export (APPEND e (lh_permit b (lh_skeleton m fs vs))) j` THEN
      EXPAND_TAC "sigs" THEN REWRITE_TAC[LH_EXPORT; LH_SKELETON; LH_PERMIT; MEM_APPEND;
        LH_GRANT_ITEM; MEM; distinctness "lh_item"];
      ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[]]);;

let LH_SKELETON_VALUES = prove
 (`!k:num->A->bool e m b fs vs v y j r.
    let root = APPEND e (lh_permit b (lh_headers m fs)) in
    let out = APPEND e (lh_permit b (lh_skeleton m fs vs)) in
    lh_bound_names e /\ lh_fresh e (lh_names fs) /\
    lh_live k root v /\ lh_agrees (lh_vocab root) v y /\
    lh_ctor_data k y out /\ lh_export out j /\ ~lh_export e j
    ==> lh_meets k y r j`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let root = `APPEND e (lh_permit b (lh_headers m fs))`
  and out = `APPEND e (lh_permit b (lh_skeleton m fs vs))` in
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`b:num->num`;`fs:lh_family list`;
    `vs:lh_view list`;`j:lh_request`] LH_SKELETON_EXPORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [LH_SKELETON_ITEMS]) THEN REWRITE_TAC[injectivity "lh_item"; distinctness "lh_item"] THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `lh_export (APPEND e (lh_permit b (lh_headers m fs))) j` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LH_EXPORT] THEN
      MAP_EVERY EXISTS_TAC [`lh_name f`;`m:num`;`lh_header f`;`list_of_seq (b:num->num) m`] THEN
      REWRITE_TAC[LH_PERMIT; MEM_APPEND; LENGTH_LIST_OF_SEQ; LH_GRANT_ITEM;
        LH_HEADERS; MEM_MAP] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC LH_MEETS_AGREE THEN MAP_EVERY EXISTS_TAC [mk_comb(`lh_vocab`,root);
         `v:lh_symbol->A list->A`] THEN
      ASM_MESON_TAC[LH_LIVE_EXPORTS; LH_LIVE; LH_PREPARED; LH_ENV_SUPPORT]];
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MEM_EXISTS_EL]) THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;out;`f:lh_family`;`i:num`;
      `list_of_seq (b:num->num) m`;`m:num`;`a:lh_term`;`r:num->num`] LH_KEPT_EXPORT) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    ANTS_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `f:lh_family` o GEN_REWRITE_RULE I [LH_CTOR_DATA]) THEN
      ANTS_TAC THENL [REWRITE_TAC[LH_LISTED; LH_PERMIT; MEM_APPEND; LH_SKELETON_ITEMS] THEN
        ASM_MESON_TAC[]; ASM_SIMP_TAC[]];
      REWRITE_TAC[LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM] THEN ASM_MESON_TAC[]]]);;

let LH_SKELETON_EXTENSION = prove
 (`!k:num->A->bool e m b cap fs ps h vs w v y.
    let root = APPEND e (lh_permit b (lh_headers m fs)) in
    let out = APPEND e (lh_permit b (lh_skeleton m fs vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_prior_uses k w e /\
    lh_check_families e m b cap fs ps h /\
    lh_live k root v /\ lh_agrees (lh_vocab e) w v /\
    lh_agrees (lh_vocab root) v y /\ lh_ctor_data k y out
    ==> lh_prior_uses k y out /\ lh_extension_data k e w out y /\ lh_live k out y`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `out = APPEND e (lh_permit b (lh_skeleton m fs vs))` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE]) THEN
  SUBGOAL_THEN `lh_prepared e /\ lh_fresh e (lh_names fs)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE; LH_CHECK_FAMILIES]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_prepared out` ASSUME_TAC THENL
   [EXPAND_TAC "out" THEN MATCH_MP_TAC LH_SKELETON_SCOPE THEN
    MAP_EVERY EXISTS_TAC [`cap:num`;`ps:lh_entry list`;`h:lh_level`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`b:num->num`;`fs:lh_family list`;`vs:lh_view list`]
    LH_SKELETON_KEYS) THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_agrees (lh_vocab e) (w:lh_symbol->A list->A) y` ASSUME_TAC THENL
   [REWRITE_TAC[LH_AGREES] THEN GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `z IN lh_vocab (APPEND e (lh_permit b (lh_headers m fs)))` ASSUME_TAC THENL
     [MP_TAC(SPECL [`e:lh_item list`;`lh_permit b (lh_headers m fs)`] LH_VOCAB_APPEND) THEN
      ASM_MESON_TAC[SUBSET]; ASM_MESON_TAC[LH_AGREES]]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_prior_uses (k:num->A->bool) y out` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_PRIOR_EXTENSION THEN MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;
      `e:lh_item list`] THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "out" THEN
    REWRITE_TAC[LH_VOCAB_APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_extension_data (k:num->A->bool) e w out y` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_CTOR_EXTENSION THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "out" THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`e:lh_item list`;`m:num`;`b:num->num`;`fs:lh_family list`;
      `vs:lh_view list`;`v:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;`j:lh_request`;
      `r:num->num`] LH_SKELETON_VALUES) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ASM_MESON_TAC[LH_PREPARED];
    ASM_MESON_TAC[LH_EXTENSION_LIVE]]);;
