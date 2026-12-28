(* K.52 ends at the whole index product. We never select an index. *)
let LH_SPINE_END = prove
 (`!xs r cap p g f a t.
    lh_spine r cap p g f a xs t ==> lh_has p g (lh_apps f xs) t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_APPS; LH_SPINE] THEN ASM_MESON_TAC[]);;

let LH_K52_VALUE = prove
 (`!k:num->A->bool w e m r cap ps us qs f d.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_k52 e m r cap ps us qs f /\
    lh_fits k w r ps d ==>
    lh_eval k w r d (lh_call (lh_name f) us qs) IN
      lh_el k (lh_eval k w r d (lh_close (lh_indices (lh_special ps us qs f))
                (lh_sort_tm (lh_height (lh_special ps us qs f)))))`,
  REWRITE_TAC[LH_K52; LET_DEF; LET_END_DEF; LH_PREFIX; LH_CALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP LH_SPINE_END) THEN REWRITE_TAC[LH_HAS] THEN
  DISCH_TAC THEN ASM_MESON_TAC[LH_RELATIVE; LH_AT_VALUE]);;

let LH_SNOC = prove
 (`!g h:A list x y. APPEND g [x] = APPEND h [y] <=> g = h /\ x = y`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `REVERSE:A list->A list`) THEN
    REWRITE_TAC[REVERSE_APPEND; REVERSE; APPEND; CONS_11] THEN MESON_TAC[REVERSE_REVERSE];
    SIMP_TAC[]]);;

let LH_CTX_LAST = prove
 (`!e m r cap g y. lh_derives e m r cap (lh_ctx (APPEND g [y]))
    ==> lh_derives e m r cap (lh_ctx g) /\
        (!a. y = lh_assume a ==> ?u. lh_derives e m r cap (lh_eq g a a (lh_sort_tm u)))`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [LH_DERIVES_CASES] THEN
  REWRITE_TAC[LH_RULE; LH_CONTEXT_RULE; LH_GOAL_DISTINCT; LH_GOAL_INJ; LH_EXT;
    LH_SNOC; APPEND_EQ_NIL; NOT_CONS_NIL; GSYM ALL_MEM; LH_FORM; LH_TYPE_EQ] THEN
  MESON_TAC[LH_ENTRY_INJ; distinctness "lh_entry"]);;

let LH_CTX_INIT = prove
 (`!xs e m r cap g. lh_derives e m r cap (lh_ctx (APPEND g xs))
    ==> lh_derives e m r cap (lh_ctx g)`,
  GEN_TAC THEN MP_TAC(ISPEC `xs:lh_entry list` REVERSE_REVERSE) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (fun c -> ONCE_DEPTH_CONV c) [GSYM th]) THEN
  SPEC_TAC(`REVERSE (xs:lh_entry list)`,`ys:lh_entry list`) THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[REVERSE; APPEND_NIL; APPEND_ASSOC] THEN ASM_MESON_TAC[LH_CTX_LAST]);;

let LH_N2_HEAD = prove
 (`!k:num->A->bool w e m r cap g a xs.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_n2 e m r cap g (CONS (lh_assume a) xs)
    ==> lh_n2 e m r cap (lh_ext g a) xs /\
        ?i. !d. lh_fits k w r g d ==> lh_eval k w r d a IN lh_class k i`,
  REWRITE_TAC[LH_N2; LH_EXT; GSYM APPEND_ASSOC; APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `lh_derives e m r cap (lh_ctx (APPEND g [lh_assume a]))` MP_TAC THENL
   [MATCH_MP_TAC LH_CTX_INIT THEN EXISTS_TAC `xs:lh_entry list` THEN
    ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_CTX_LAST) THEN REWRITE_TAC[LH_ENTRY_INJ] THEN
  MESON_TAC[LH_AT_SORT; LH_RELATIVE; ASSUME `oc_sizes (k:num->A->bool)`;
    ASSUME `lh_realization (k:num->A->bool) w e m r cap`]);;

let LH_CURRY_TELESCOPE = new_recursive_definition list_RECURSION
 `(!k:num->A->bool w r d f:(num->A)->A. lh_curry_telescope k w r d [] f = f d) /\
  (!k w r d z zs f. lh_curry_telescope k w r d (CONS z zs) f =
     lh_lam k (lh_eval k w r d (@a. z = lh_assume a))
       (\x. lh_curry_telescope k w r (lh_push x d) zs f))`;;

let LH_CURRY_TELESCOPE_STEP = prove
 (`!k:num->A->bool w r d a zs f.
    lh_curry_telescope k w r d (CONS (lh_assume a) zs) f =
    lh_lam k (lh_eval k w r d a) (\x. lh_curry_telescope k w r (lh_push x d) zs f)`,
  REWRITE_TAC[LH_CURRY_TELESCOPE; LH_ENTRY_INJ; SELECT_REFL; MESON[SELECT_REFL] `!x:A. (@y. x = y) = x`]);;

let LH_TYPED_ABSTRACT = prove
 (`!es k:num->A->bool w e m r cap g f z j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es /\
    (!d. lh_fits k w r (APPEND g es) d ==>
         lh_eval k w r d z IN lh_class k j /\ f d IN lh_el k (lh_eval k w r d z))
    ==> ?i. !d. lh_fits k w r g d ==>
      lh_eval k w r d (lh_close es z) IN lh_class k i /\
      lh_curry_telescope k w r d es f IN lh_el k (lh_eval k w r d (lh_close es z))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_CLOSE; ITLIST; APPEND_NIL; LH_CURRY_TELESCOPE] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_BINDERS; ALL] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`g:lh_entry list`;`a:lh_term`;`t:lh_entry list`] LH_N2_HEAD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `l:num`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`lh_ext g a`;`f:(num->A)->A`;`z:lh_term`;`j:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LH_BINDERS] THEN REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN EXISTS_TAC `lh_imax l i` THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LH_CURRY_TELESCOPE_STEP; LH_CLOSE; ITLIST; LH_BIND; LH_EVAL] THEN
  REWRITE_TAC[GSYM LH_CLOSE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_PI_FORM; MATCH_MP_TAC LH_LAM_IN THEN MAP_EVERY EXISTS_TAC [`l:num`;`i:num`]] THEN
  ASM_SIMP_TAC[LH_TYPED; LH_SECTION] THEN ASM_MESON_TAC[LH_FITS_EXT]);;

let LH_COPY_TYPE = prove
 (`!k:num->A->bool w e m r cap ps a h f.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders (lh_indices a) /\
    lh_n2 e m r cap ps (lh_indices a) /\ lh_q1 r h a /\
    (!d. lh_fits k w r (APPEND ps (lh_indices a)) d ==> f d IN lh_class k (lh_leval r h))
    ==> !d. lh_fits k w r ps d ==>
      lh_curry_telescope k w r d (lh_indices a) f IN
      lh_el k (lh_eval k w r d (lh_close (lh_indices a) (lh_sort_tm (lh_height a))))`,
  REWRITE_TAC[LH_Q1] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`lh_indices a`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`ps:lh_entry list`;`f:(num->A)->A`;
    `lh_sort_tm (lh_height a)`;`SUC (lh_leval r h)`] LH_TYPED_ABSTRACT) THEN
  ASM_SIMP_TAC[LH_EVAL; LH_SORT_CLASS; LH_EL_POINTS] THEN MESON_TAC[]);;

(* Uniqueness at a partial index prefix. The quantified comparison
   is vacuous on a branch with no completion. *)
let LH_LAM_UNIQUE = prove
 (`!k:num->A->bool i j a b f z.
    oc_sizes k /\ lh_typed k i j a b /\ lh_section k a b f /\
    z IN lh_el k (lh_pi k a b) /\
    (!x. x IN lh_el k a /\ lh_app k z x IN lh_el k (b x) ==> lh_app k z x = f x)
    ==> z = lh_lam k a f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`k:num->A->bool`;`i:num`;`j:num`;`a:A`;`b:A->A`] in
  MP_TAC(ISPECL (args @ [`z:A`;`lh_lam (k:num->A->bool) a f`]) LH_FUN_EXT) THEN
  MP_TAC(ISPECL (args @ [`f:A->A`]) LH_LAM_IN) THEN
  MP_TAC(ISPECL (args @ [`f:A->A`]) LH_BETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun eq -> GEN_REWRITE_TAC I [eq]) THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_APP_IN THEN
  MAP_EVERY EXISTS_TAC [`i:num`;`j:num`;`a:A`] THEN ASM_REWRITE_TAC[]);;

let LH_PREFIX_EXT = prove
 (`!es k:num->A->bool w e m r cap g f z j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es /\
    (!d. lh_fits k w r (APPEND g es) d ==>
         lh_eval k w r d z IN lh_class k j /\ f d IN lh_el k (lh_eval k w r d z))
    ==> !d y. lh_fits k w r g d /\ y IN lh_el k (lh_eval k w r d (lh_close es z)) /\
              (!xs u. lh_walk_fields k w r d es xs u ==> lh_run_args k y xs = f u)
              ==> y = lh_curry_telescope k w r d es f`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_WALK_FIELDS; LH_CURRY_TELESCOPE] THEN MESON_TAC[LH_RUN_ARGS]; ALL_TAC] THEN
  REWRITE_TAC[LH_BINDERS; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`g:lh_entry list`;`a:lh_term`;`t:lh_entry list`] LH_N2_HEAD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `l:num`)) THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`lh_ext g a`;`f:(num->A)->A`;`z:lh_term`;`j:num`] in
  FIRST_X_ASSUM(MP_TAC o SPECL args) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_BINDERS] THEN REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND] THEN
    ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (`t:lh_entry list`::args) LH_TYPED_ABSTRACT) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_BINDERS] THEN REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND] THEN
    ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `i:num`)] THEN
  REWRITE_TAC[LH_CLOSE; ITLIST; LH_BIND; LH_EVAL; LH_CURRY_TELESCOPE_STEP] THEN
  REWRITE_TAC[GSYM LH_CLOSE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_LAM_UNIQUE THEN MAP_EVERY EXISTS_TAC [`l:num`;`i:num`;
     `\x:A. lh_eval k w r (lh_push x d) (lh_close t z)`] THEN
  ASM_REWRITE_TAC[LH_TYPED; LH_SECTION] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[LH_FITS_EXT]; ASM_MESON_TAC[LH_FITS_EXT]; REPEAT STRIP_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LH_FITS_EXT] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`CONS (x:A) xs`;`u:num->A`]) THEN
  ASM_REWRITE_TAC[LH_WALK_FIELDS; LH_RUN_ARGS; CONS_11; LH_ENTRY_INJ] THEN ASM_MESON_TAC[]);;

let LH_K52_EXT = prove
 (`!k:num->A->bool w e sigs m r cap ps us qs f d h a c.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_realization k w sigs m r cap /\
    lh_k52 sigs m r cap ps us qs f /\
    lh_fits k w r ps d /\ a = lh_special ps us qs f /\ lh_binders (lh_indices a) /\
    lh_n2 e m r cap ps (lh_indices a) /\ lh_q1 r h a /\
    (!u. lh_fits k w r (APPEND ps (lh_indices a)) u ==> c u IN lh_class k (lh_leval r h)) /\
    (!xs u. lh_walk_fields k w r d (lh_indices a) xs u ==>
      lh_run_args k (lh_eval k w r d (lh_call (lh_name f) us qs)) xs = c u)
    ==> lh_eval k w r d (lh_call (lh_name f) us qs) =
        lh_curry_telescope k w r d (lh_indices a) c`,
  REWRITE_TAC[LH_Q1] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`lh_indices a`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`ps:lh_entry list`;`c:(num->A)->A`;
    `lh_sort_tm (lh_height a)`;`SUC (lh_leval r h)`] LH_PREFIX_EXT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LH_EVAL] THEN ASM_MESON_TAC[LH_SORT_CLASS; LH_EL_POINTS];
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[LH_K52_VALUE]]);;

(* In the source rule only the public application sees the temporary
   signatures. The index telescope was checked in the predecessor. *)
let LH_EXPANSION_GUARDS = prove
 (`!e m r cap fs ps h keys hits wide vs gs us qs f.
    lh_expansion e m r cap fs ps h keys hits wide vs /\
    MEM (lh_nested gs us qs) keys /\ MEM f gs ==>
    lh_k52 (APPEND e (lh_permit r (lh_headers m fs))) m r cap ps us qs f /\
    lh_n2 e m r cap ps (lh_indices (lh_special ps us qs f)) /\
    lh_q1 r h (lh_special ps us qs f)`,
  REWRITE_TAC[LH_EXPANSION; LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lh_nested gs us qs`) THEN
  ASM_REWRITE_TAC[LH_COPY_GUARDS; GSYM ALL_MEM; LET_DEF; LET_END_DEF] THEN
  ASM_MESON_TAC[]);;

let LH_PUBLIC_PREFIX = prove
 (`!k:num->A->bool w e m r cap fs ps h keys hits wide vs gs us qs f d c.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let a = lh_special ps us qs f in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_realization k w sigs m r cap /\
    lh_expansion e m r cap fs ps h keys hits wide vs /\
    MEM (lh_nested gs us qs) keys /\ MEM f gs /\
    lh_fits k w r ps d /\ lh_binders (lh_indices a) /\
    (!u. lh_fits k w r (APPEND ps (lh_indices a)) u ==> c u IN lh_class k (lh_leval r h)) /\
    (!xs u. lh_walk_fields k w r d (lh_indices a) xs u ==>
      lh_run_args k (lh_eval k w r d (lh_call (lh_name f) us qs)) xs = c u)
    ==> lh_eval k w r d (lh_call (lh_name f) us qs) =
        lh_curry_telescope k w r d (lh_indices a) c`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_K52_EXT THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`APPEND e (lh_permit r (lh_headers m fs))`;
    `m:num`;`cap:num`;`ps:lh_entry list`;`h:lh_level`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_EXPANSION_GUARDS]);;
