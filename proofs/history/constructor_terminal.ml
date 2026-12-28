(* Compute the exact value on a fitting final stack. The parameters
   may start above an arbitrary tail. The right-hand side never
   searches the carrier for an inhabitant. *)
let LH_RESULT_TERM = new_definition
 `lh_result_term m f ds js =
    lh_call (lh_name f) (lh_formals m)
      (APPEND (lh_vars (LENGTH (lh_pars f)) (LENGTH (ds:lh_entry list))) js)`;;

let LH_CTOR_BODY = new_definition
 `lh_ctor_body (k:num->A->bool) v m r h f j ds js p =
    lh_make k (lh_leval r h) (lh_eval k v r p (lh_result_term m f ds js))
      j (REVERSE (list_of_seq p (LENGTH ds)))`;;

let LH_CTOR_FACTS = prove
 (`!e m r cap fs ps h f j c qs ds js.
    let env = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_check_families e m r cap fs ps h /\ MEM f fs /\
    j < LENGTH (lh_ctors f) /\ EL j (lh_ctors f) = lh_con c qs ds js
    ==> lh_binders (APPEND qs ds) /\ lh_n2 env m r cap [] (APPEND qs ds) /\
        LENGTH (lh_pars f) = LENGTH ps /\ LENGTH qs = LENGTH ps /\
        LENGTH js = LENGTH (lh_indices f) /\
        lh_prefix env m r cap (lh_derives env m r cap) (APPEND qs ds)
          (lh_name f) (lh_formals m)
          (APPEND (lh_vars (LENGTH ps) (LENGTH ds)) js) (lh_sort_tm (lh_height f))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (lh_con c qs ds js) (lh_ctors f)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM_EL]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_binders ds` ASSUME_TAC THENL
   [MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
      `ps:lh_entry list`;`h:lh_level`;`f:lh_family`;`lh_con c qs ds js`] LH_FIELD_BINDERS) THEN
    ASM_REWRITE_TAC[LH_FIELDS]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]) THEN
  SUBGOAL_THEN `lh_header_ok e m r cap ps h f /\
    lh_ctor_ok (APPEND e (lh_permit r (lh_headers m fs))) m r cap fs ps h f (lh_con c qs ds js)`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_HEADER_OK; LH_CTOR_OK; LET_DEF; LET_END_DEF; LH_N2; APPEND] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_BINDERS; ALL_APPEND] THEN
  REWRITE_TAC[GSYM LH_BINDERS] THEN ASM_MESON_TAC[LH_ALIGN_BINDERS; LH_ALIGN_ARITY]);;

let LH_CTOR_END = prove
 (`!k:num->A->bool w v e m r cap fs ps h f j c qs ds js p.
    let env = APPEND e (lh_permit r (lh_headers m fs)) in
    let a = lh_eval k v r p (lh_result_term m f ds js) in
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v env m r cap /\ lh_check_families e m r cap fs ps h /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\ EL j (lh_ctors f) = lh_con c qs ds js /\
    lh_owner_laws k w v m r ps h f /\ lh_fits k v r (APPEND qs ds) p
    ==> lh_restored_fibre k (lh_leval r h) (lh_name f) (list_of_seq r m)
          (MAP (lh_eval k v r p) (lh_vars (LENGTH ps) (LENGTH ds)))
          (MAP (lh_eval k v r p) js)
          (lh_ctor_meanings k v r (\i. p (LENGTH ds + i)) f) a /\
        a IN lh_class k (lh_leval r h) /\
        lh_ctor_body k v m r h f j ds js p IN lh_el k a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`f:lh_family`;`j:num`;`c:num`;
    `qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`] LH_CTOR_FACTS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_BINDERS; ALL_APPEND] THEN
  REWRITE_TAC[GSYM LH_BINDERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ds:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `r:num->num`;`qs:lh_entry list`;`p:num->A`] LH_FITS_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:num->A`
    (X_CHOOSE_THEN `ys:A list` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_WALK_SEQUENCE) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;
    `h:lh_level`;`f:lh_family`;`APPEND qs ds:lh_entry list`;`p:num->A`;
    `lh_vars (LENGTH (ps:lh_entry list)) (LENGTH (ds:lh_entry list))`;
    `js:lh_term list`;`lh_sort_tm (lh_height f)`] LH_RESULT_WALK) THEN
  let read = MATCH_MP LH_READ_BELOW_FIELDS
    (ASSUME `lh_walk_fields (k:num->A->bool) v r u ds ys p`) in
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; read; REWRITE_CONV
    [LH_VARS; LENGTH_REVERSE; LENGTH_LIST_OF_SEQ] `LENGTH (lh_vars n i)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_READ_SAME) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;
    `h:lh_level`;`f:lh_family`;`j:num`;`lh_con c qs ds js`;
    `REVERSE (list_of_seq (u:num->A) (LENGTH (ps:lh_entry list)))`;`d:num->A`;
    `u:num->A`;`ys:A list`;`p:num->A`;`MAP (lh_eval (k:num->A->bool) v r p) js`] LH_OWNER_INTRO) THEN
  SUBGOAL_THEN `(\i. (p:num->A) (LENGTH (ds:lh_entry list) + i)) = u` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[LH_WALK_FIELDS_OFFSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[LET_DEF; LET_END_DEF; LH_FIELDS; LH_RESULTS; LH_CTOR_BODY;
    LH_RESULT_TERM; LH_RUN_CALL; LH_FORMAL_KEY; MAP_APPEND; read]);;

let LH_CONSTRUCTOR = new_recursive_definition LH_CTOR_RECURSION
 `!k:num->A->bool v m r h f j c qs ds js.
    lh_constructor k v m r h f j (lh_con c qs ds js) =
      lh_curry_telescope k v r (\i. lh_star k) (APPEND qs ds)
        (lh_ctor_body k v m r h f j ds js)`;;

let LH_CONSTRUCTOR_TERMINAL = prove
 (`!k:num->A->bool w v e m r cap fs ps h f j c qs ds js.
    let env = APPEND e (lh_permit r (lh_headers m fs)) in
    let op = lh_constructor k v m r h f j (lh_con c qs ds js) in
    let typ = lh_eval k v r (\i. lh_star k) (lh_con_type m f (lh_con c qs ds js)) in
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v env m r cap /\ lh_check_families e m r cap fs ps h /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\ EL j (lh_ctors f) = lh_con c qs ds js /\
    lh_owner_laws k w v m r ps h f
    ==> (?i. typ IN lh_class k i) /\ op IN lh_el k typ /\
        (!p. lh_fits k v r (APPEND qs ds) p ==>
            let a = lh_eval k v r p (lh_result_term m f ds js) in
            a IN lh_class k (lh_leval r h) /\
            lh_ctor_body k v m r h f j ds js p IN lh_el k a) /\
        (!xs u ys p.
          lh_walk_fields k v r (\i. lh_star k) qs xs u /\
          lh_walk_fields k v r u ds ys p ==>
          let a = lh_eval k v r p (lh_result_term m f ds js) in
          lh_run_args k op (APPEND xs ys) = lh_make k (lh_leval r h) a j ys /\
          lh_make k (lh_leval r h) a j ys IN lh_el k a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`f:lh_family`;`j:num`;`c:num`;
    `qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`] in
  MP_TAC(SPECL params LH_CTOR_FACTS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  let term = ISPECL ([`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `v:lh_symbol->A list->A`] @ params) LH_CTOR_END in
  let args = [`APPEND qs ds:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `APPEND e (lh_permit r (lh_headers m fs))`;`m:num`;`r:num->num`;`cap:num`;
    `[]:lh_entry list`;`lh_ctor_body (k:num->A->bool) v m r h f j ds js`;
    `lh_result_term m f ds js`;`lh_leval r h`] in
  MP_TAC(ISPECL args LH_RUN_TELESCOPE) THEN MP_TAC(ISPECL args LH_TYPED_ABSTRACT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[APPEND; REWRITE_RULE[LET_DEF; LET_END_DEF] term];
    DISCH_THEN(X_CHOOSE_THEN `i:num` (MP_TAC o SPEC `\i:num. lh_star (k:num->A->bool)`))] THEN
  REWRITE_TAC[LH_FITS_EMPTY] THEN STRIP_TAC THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[APPEND; REWRITE_RULE[LET_DEF; LET_END_DEF] term]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `lh_con_type m f (lh_con c qs ds js) =
    lh_close (APPEND qs ds) (lh_result_term m f ds js)` SUBST1_TAC THENL
   [REWRITE_TAC[LH_CON_TYPE; LH_CON_TAIL; LH_CLOSE; ITLIST_APPEND; LH_RESULT_TERM];
    ALL_TAC] THEN
  REWRITE_TAC[LH_CONSTRUCTOR] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] term];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `lh_walk_fields (k:num->A->bool) v r (\i. lh_star k)
       (APPEND qs ds) (APPEND xs ys) p` ASSUME_TAC THENL
     [MATCH_MP_TAC LH_WALK_JOIN THEN EXISTS_TAC `u:num->A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`\i:num. lh_star (k:num->A->bool)`;
      `APPEND xs ys:A list`;`p:num->A`]) THEN ASM_REWRITE_TAC[LH_FITS_EMPTY] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPEC `p:num->A` (REWRITE_RULE[LET_DEF; LET_END_DEF] term)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      MP_TAC(ISPECL [`APPEND qs ds:lh_entry list`;`k:num->A->bool`;
        `v:lh_symbol->A list->A`;`r:num->num`;`[]:lh_entry list`;
        `\i:num. lh_star (k:num->A->bool)`;`APPEND xs ys:A list`;`p:num->A`] LH_WALK_FITS) THEN
      ASM_REWRITE_TAC[LH_FITS_EMPTY; APPEND]; ALL_TAC] THEN
    MP_TAC(MATCH_MP LH_WALK_SEQUENCE (ASSUME `lh_walk_fields (k:num->A->bool) v r u ds ys p`)) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_CTOR_BODY] THEN MESON_TAC[]]);;
