(* A list of classifiers, fixed before varying the earlier values.
   This includes the case where a domain has no inhabitants. *)
let LH_CLASS_PATH = new_recursive_definition list_RECURSION
 `(!k:num->A->bool w r d is. lh_class_path k w r d [] is <=> is = []) /\
  (!k w r d z zs is. lh_class_path k w r d (CONS z zs) is <=>
     ?a i js. z = lh_assume a /\ is = CONS i js /\
       lh_eval k w r d a IN lh_class k i /\
       (!x. x IN lh_el k (lh_eval k w r d a)
            ==> lh_class_path k w r (lh_push x d) zs js))`;;

let LH_CLASS_PATH_CONS = prove
 (`!k:num->A->bool w r d a es i js.
    lh_class_path k w r d (CONS (lh_assume a) es) (CONS i js) <=>
    lh_eval k w r d a IN lh_class k i /\
    (!x. x IN lh_el k (lh_eval k w r d a)
         ==> lh_class_path k w r (lh_push x d) es js)`,
  REWRITE_TAC[LH_CLASS_PATH; CONS_11; LH_ENTRY_INJ] THEN MESON_TAC[]);;

let LH_N2_PATH = prove
 (`!es k:num->A->bool w e m r cap g.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es
    ==> ?is. !d. lh_fits k w r g d ==> lh_class_path k w r d es is`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_CLASS_PATH] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_BINDERS; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`g:lh_entry list`;`a:lh_term`;`t:lh_entry list`] LH_N2_HEAD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `l:num`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`lh_ext g a`]) THEN
  ASM_REWRITE_TAC[LH_BINDERS] THEN DISCH_THEN(X_CHOOSE_TAC `js:num list`) THEN
  EXISTS_TAC `CONS l (js:num list)` THEN REWRITE_TAC[LH_CLASS_PATH_CONS] THEN
  ASM_MESON_TAC[LH_FITS_EXT]);;

let LH_PARALLEL_PATH = prove
 (`!es k:num->A->bool w r d y rho q zs f:(num->A)->B g is.
    lh_parallel k w r d es y rho q zs f g /\ lh_class_path k w r d es is
    ==> lh_class_path k y rho q zs is`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PARALLEL; LH_CLASS_PATH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL [ASM_REWRITE_TAC[LH_CLASS_PATH]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_CLASS_PATH_CONS] THEN
  SUBGOAL_THEN `a':lh_term = a` SUBST_ALL_TAC THENL [ASM_MESON_TAC[LH_ENTRY_INJ]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; GEN_TAC THEN DISCH_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`r:num->num`;`lh_push (x:A) d`;
    `f:(num->A)->B`;`g:(num->A)->B`] THEN ASM_MESON_TAC[]);;

let LH_TREN_PATH = prove
 (`!es k:num->A->bool w r d u is.
    lh_class_path k w r (d o u) es is
    ==> lh_class_path k w r d (lh_tren u es) is`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_CLASS_PATH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_TREN; LH_TSUB; LH_CLASS_PATH; LH_EMAP; LH_LIFT_REN;
    GSYM LH_RENAME_AS_SUB; LH_ENTRY_INJ; CONS_11] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  ASM_REWRITE_TAC[LH_EVAL_RENAME; GSYM LH_TREN] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LH_PUSH_RENAME]);;

let LH_PATH_ELIM = prove
 (`!es k:num->A->bool y rho d is z j.
    oc_sizes k /\ lh_class_path k y rho d es is /\
    (!xs u. lh_walk_fields k y rho d es xs u ==> lh_eval k y rho u z IN lh_class k j)
    ==> lh_eval k y rho d (lh_close es z) IN lh_class k (ITLIST lh_imax is j) /\
        !xs u v. lh_walk_fields k y rho d es xs u /\
                 v IN lh_el k (lh_eval k y rho d (lh_close es z))
                 ==> lh_run_args k v xs IN lh_el k (lh_eval k y rho u z)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_WALK_FIELDS; LH_CLASS_PATH; LH_CLOSE; ITLIST] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ITLIST] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `[]:A list` THEN REWRITE_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_RUN_ARGS]];
    REWRITE_TAC[LH_CLASS_PATH] THEN REPEAT GEN_TAC THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN lh_el k (lh_eval k y rho d a) ==>
      lh_eval k y rho (lh_push x d) (lh_close t z) IN lh_class k (ITLIST lh_imax js j) /\
      !xs u v. lh_walk_fields k y rho (lh_push x d) t xs u /\
               v IN lh_el k (lh_eval k y rho (lh_push x d) (lh_close t z))
               ==> lh_run_args k v xs IN lh_el k (lh_eval k y rho u z)`
    ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`CONS (x:A) xs`;`u:num->A`]) THEN
    ASM_REWRITE_TAC[LH_WALK_FIELDS; CONS_11; LH_ENTRY_INJ] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `lh_typed (k:num->A->bool) i (ITLIST lh_imax js j) (lh_eval k y rho d a)
      (\x. lh_eval k y rho (lh_push x d) (lh_close t z))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LH_TYPED]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_CLOSE; ITLIST; LH_BIND; LH_EVAL; LH_WALK_FIELDS; LH_ENTRY_INJ] THEN
  REWRITE_TAC[GSYM LH_CLOSE] THEN CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_PI_FORM]; REPEAT GEN_TAC THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[LH_RUN_ARGS] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LH_APP_IN THEN MAP_EVERY EXISTS_TAC
   [`i:num`;`ITLIST lh_imax js j`;`lh_eval (k:num->A->bool) y rho d a`] THEN
  ASM_MESON_TAC[]);;
