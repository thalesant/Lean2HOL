(* A sort telescope cannot carry a masked value, including when
   its first remaining domain is empty. No completion is required. *)
let LH_SORT_TELESCOPE_CLEAR = prove
 (`!es k:num->A->bool v e m r cap g h d y N.
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es /\ lh_fits k v r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    y IN lh_el k (lh_eval k v r d (lh_close es (lh_sort_tm h)))
    ==> ~N y`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_BINDERS; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC LH_CLASS_UNMASKED THEN
    MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`lh_leval r h`] THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_CLOSE; ITLIST; LH_EVAL]) THEN
    ASM_MESON_TAC[LH_EL_POINTS]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_N2_HEAD o
    fun th -> CONJ (ASSUME `oc_sizes (k:num->A->bool)`)
      (CONJ (ASSUME `lh_realization (k:num->A->bool) v e m r cap`) th)) THEN
  MP_TAC(ISPECL [`t:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`lh_ext g a`;
    `lh_sort_tm h'`;`SUC (lh_leval r h')`] LH_FORM_CLOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LH_BINDERS; LH_EVAL; LH_SORT_CLASS]; DISCH_THEN(X_CHOOSE_TAC `j:num`)] THEN
  MATCH_MP_TAC LH_PRODUCT_UNMASKED THEN MAP_EVERY EXISTS_TAC
    [`k:num->A->bool`;`i:num`;`j:num`;`lh_eval (k:num->A->bool) v r d a`;
     `\x:A. lh_eval (k:num->A->bool) v r (lh_push x d) (lh_close t (lh_sort_tm h'))`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CLOSE; ITLIST; LH_BIND; LH_EVAL]) THEN
  ASM_REWRITE_TAC[LH_CLOSE; LH_TYPED] THEN ASM_MESON_TAC[LH_FITS_EXT]);;

let LH_CLEAR_PARAMETERS = prove
 (`!ts k:num->A->bool v e m r cap g level d u N base f ps rs.
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_binders (APPEND ps rs) /\
    lh_n2 e m r cap g (APPEND ps rs) /\ lh_fits k v r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    lh_walk_fields k v r d ps (MAP (lh_eval k v r base) ts) u /\
    lh_eval k v r base f IN lh_el k (lh_eval k v r d (lh_close (APPEND ps rs) (lh_sort_tm level)))
    ==> lh_clear N (lh_eval k v r base) f ts`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  (MP_TAC(ISPECL [`APPEND ps (rs:lh_entry list)`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`g:lh_entry list`;`level:lh_level`;
    `d:num->A`;`lh_eval (k:num->A->bool) v r base f`;`N:A->bool`] LH_SORT_TELESCOPE_CLEAR) THEN
   ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
   ASM_REWRITE_TAC[LH_CLEAR]) THEN
  MP_TAC(ISPEC `ps:lh_entry list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `z:lh_entry` (X_CHOOSE_THEN `zs:lh_entry list` SUBST_ALL_TAC))) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_WALK_FIELDS; MAP; NOT_CONS_NIL]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_WALK_FIELDS]) THEN REWRITE_TAC[MAP; CONS_11] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:lh_term` (X_CHOOSE_THEN `x:A`
    (X_CHOOSE_THEN `xs:A list` (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)))) THEN
  SUBST_ALL_TAC(SYM(ASSUME `lh_eval (k:num->A->bool) v r base h = x`)) THEN
  SUBST_ALL_TAC(SYM(ASSUME `MAP (lh_eval (k:num->A->bool) v r base) t = xs`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND; LH_BINDERS; ALL]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`r:num->num`;
    `cap:num`;`g:lh_entry list`;`a:lh_term`;`APPEND zs (rs:lh_entry list)`] LH_N2_HEAD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `i:num`)) THEN
  MP_TAC(ISPECL [`APPEND zs (rs:lh_entry list)`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`lh_ext g a`;
    `lh_sort_tm level`;`SUC (lh_leval r level)`] LH_FORM_CLOSE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LH_BINDERS; LH_EVAL; LH_SORT_CLASS]; DISCH_THEN(X_CHOOSE_TAC `j:num`)] THEN
  FIRST_X_ASSUM(MP_TAC o ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`lh_ext g a`;`level:lh_level`;
    `lh_push (lh_eval (k:num->A->bool) v r base h) d`;`u:num->A`;`N:A->bool`;`base:num->A`;
    `lh_apply f h`;`zs:lh_entry list`;`rs:lh_entry list`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[LH_BINDERS; LH_FITS_EXT; LH_EVAL] THEN
  MATCH_MP_TAC LH_APP_IN THEN MAP_EVERY EXISTS_TAC [`i:num`;`j:num`;`lh_eval (k:num->A->bool) v r d a`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CLOSE; ITLIST; LH_BIND; LH_EVAL]) THEN
  ASM_REWRITE_TAC[LH_CLOSE; LH_TYPED] THEN ASM_MESON_TAC[LH_FITS_EXT]);;

let LH_HEADER_PARAMETER_CLEAR = prove
 (`!k:num->A->bool v e m r cap fs ps h i xs d N.
    oc_sizes k /\ lh_realization k v e m r cap /\
    lh_live k (APPEND e (lh_permit r (lh_headers m fs))) v /\
    lh_check_families e m r cap fs ps h /\ i < LENGTH fs /\
    lh_walk_fields k v r (\j. lh_star k) ps xs d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7)
    ==> lh_clear N (lh_eval k v r d) (lh_const_tm (lh_name (EL i fs)) (lh_formals m))
          (lh_vars (LENGTH ps) 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HEADER_FACTS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`lh_vars (LENGTH (ps:lh_entry list)) 0`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`[]:lh_entry list`;`lh_height (EL i fs)`;
    `\j:num. lh_star (k:num->A->bool)`;`d:num->A`;`N:A->bool`;`d:num->A`;
    `lh_const_tm (lh_name (EL i fs)) (lh_formals m)`;`lh_pars (EL i fs)`;
    `lh_indices (EL i fs)`] LH_CLEAR_PARAMETERS) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[LH_BINDERS; ALL_APPEND]; REWRITE_TAC[LH_FITS_EMPTY];
    REWRITE_TAC[LH_VARS; GSYM MAP_REVERSE; MAP_LIST_OF_SEQ; o_DEF; ADD_CLAUSES; LH_EVAL; ETA_AX] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_WALK_SEQUENCE) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_ALIGN_WALK; LH_FITS_EMPTY];
    REWRITE_TAC[LH_CLOSE; ITLIST_APPEND; LH_EVAL; LH_FORMAL_KEY] THEN
    ASM_MESON_TAC[REWRITE_RULE[LH_HEADER; LH_CLOSE] LH_HEADER_MEMBER]]);;
