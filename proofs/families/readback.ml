(* A property at all complete legal argument tuples. In particular
   there is one endpoint for [] and none beyond an empty domain. *)
let LH_ALONG = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d p. lh_along k v d [] p <=> p d) /\
  (!k v d a es p. lh_along k v d (CONS a es) p <=>
      !x. x IN lh_el k (v d a) ==> lh_along k v (lh_push x d) es p)`;;

let LH_ALONG_MONO = prove
 (`!es k:num->A->bool v d p q.
     lh_along k v d es p /\ (!u. p u ==> q u) ==> lh_along k v d es q`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ALONG] THEN ASM_MESON_TAC[]);;

let LH_BRANCH_PI = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d f. lh_branch_pi k v d [] f = (f d:A)) /\
  (!k v d a es f. lh_branch_pi k v d (CONS a es) f =
     lh_pi k (v d a) (\x. lh_branch_pi k v (lh_push x d) es f))`;;

(* The lookahead test uses compact domains alone. No carrier for a
   recursive endpoint is consulted by this calculation. *)
let LH_PREVIEW = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d n t:num->(num->A)->A.
     lh_preview k v d [] n t = t n d) /\
  (!k v d a es n t. lh_preview k v d (CONS a es) n t =
     if lh_samples k v d (CONS a es) = {} then lh_top k
     else if n = 0 then lh_tag k 13 [v d a]
     else lh_tag k 14 [v d a;lh_graph k (lh_el k (v d a))
                           (\x. lh_preview k v (lh_push x d) es (PRE n) t)])`;;

let LH_GRAPH_STAGE = prove
 (`!k:num->A->bool h d f.
    oc_sizes k /\ lh_small k h d /\ (!x. x IN d ==> f x IN lh_stage k h)
    ==> lh_graph k d f IN lh_stage k h`,
  MESON_TAC[LH_GRAPH_PACK]);;

let LH_PREVIEW_SMALL = prove
 (`!es k:num->A->bool v h d n t.
    oc_sizes k /\ 0 < h /\ lh_bounded k v h d es /\
    lh_along k v d es (\u. !m. m <= n ==> t m u IN lh_stage k h)
    ==> lh_preview k v d es n t IN lh_stage k h`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_BOUNDED; LH_ALONG; LH_PREVIEW] THENL
   [SIMP_TAC[LE_REFL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  COND_CASES_TAC THENL [ASM_SIMP_TAC[LH_BASIC_STAGE]; ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC LH_TAG_STAGE THEN
  ASM_SIMP_TAC[ALL; LH_VISIBLE_SIZE] THEN
  MATCH_MP_TAC LH_GRAPH_STAGE THEN
  ASM_SIMP_TAC[LH_VISIBLE_SIZE] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC LH_ALONG_MONO THEN
  EXISTS_TAC `\u:num->A. !m. m <= n ==> t' m u IN lh_stage (k:num->A->bool) h'` THEN
  ASM_SIMP_TAC[] THEN MESON_TAC[ARITH_RULE `!m n. m <= PRE n ==> m <= n`]);;

let LH_PI_POSITIVE = prove
 (`!k:num->A->bool h a b.
    oc_sizes k /\ 0 < h /\ lh_visible k h a /\
    (!x. x IN lh_el k a ==> b x IN lh_class k h)
    ==> lh_pi k a b IN lh_class k h /\
        (lh_pi k a b IN lh_truths k <=> lh_collapses k a b) /\
        (lh_pi k a b = lh_top k <=> lh_collapses k a b) /\
        (~lh_collapses k a b ==> lh_proper k a b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_VISIBLE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_typed (k:num->A->bool) i h a b` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LH_TYPED]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_pi (k:num->A->bool) a b IN lh_class k h` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`h:num`;`a:A`;`b:A->A`] LH_PI_FORM) THEN
    ASM_SIMP_TAC[LH_IMAX; ARITH_RULE `i <= h ==> MAX i h = h`; ARITH_RULE `0 < h ==> ~(h = 0)`]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `lh_collapses (k:num->A->bool) a b` THENL
   [SUBGOAL_THEN `lh_pi (k:num->A->bool) a b = lh_top k` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[LH_PI; LH_PRP] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[LH_COLLAPSES]) THEN COND_CASES_TAC THEN ASM_MESON_TAC[LH_TRUTH_POS];
      ASM_REWRITE_TAC[LH_TRUTHS; IN_INSERT]];
    SUBGOAL_THEN `lh_proper (k:num->A->bool) a b` ASSUME_TAC THENL
     [REWRITE_TAC[LH_PROPER] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(lh_pi (k:num->A->bool) a b = lh_top k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_PI_LABEL; LH_BASIC_LABELS; ARITH_RULE `~(5 = 1)`];
      ASM_MESON_TAC[LH_TRUTH_POS]]]);;

let LH_BRANCH_STATUS = prove
 (`!es k:num->A->bool v h d f.
    oc_sizes k /\ 0 < h /\ lh_bounded k v h d es /\
    lh_along k v d es (\u. f u IN lh_class k h /\ ~(f u IN lh_truths k))
    ==> lh_branch_pi k v d es f IN lh_class k h /\
        (lh_branch_pi k v d es f IN lh_truths k <=> lh_samples k v d es = {}) /\
        (lh_branch_pi k v d es f = lh_top k <=> lh_samples k v d es = {})`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ALONG; LH_BOUNDED; LH_BRANCH_PI] THENL
   [REWRITE_TAC[LH_SAMPLES; NOT_INSERT_EMPTY; LH_TRUTHS; IN_INSERT] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`h':num`;`(v:(num->A)->lh_term->A) d h`;
      `\x:A. lh_branch_pi (k:num->A->bool) v (lh_push x d) t f`] LH_PI_POSITIVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LH_NO_SAMPLE; LH_COLLAPSES] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC (TAUT `(p ==> (q <=> r)) ==> ((p ==> q) <=> (p ==> r))`) THEN
    DISCH_TAC THEN FIRST_X_ASSUM(fun th -> MP_TAC(SPECL
      [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`h':num`;`lh_push (x:A) d`;`f:(num->A)->A`] th)) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[]]);;

let LH_BRANCH_PROPER = prove
 (`!k:num->A->bool v h d a es f.
    oc_sizes k /\ 0 < h /\ lh_bounded k v h d (CONS a es) /\
    lh_along k v d (CONS a es) (\u. f u IN lh_class k h /\ ~(f u IN lh_truths k)) /\
    ~(lh_samples k v d (CONS a es) = {})
    ==> lh_proper k (v d a) (\x. lh_branch_pi k v (lh_push x d) es f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_ALONG; LH_BOUNDED; LH_NO_SAMPLE] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`h:num`;`(v:(num->A)->lh_term->A) d a`;
      `\x:A. lh_branch_pi (k:num->A->bool) v (lh_push x d) es f`] LH_PI_POSITIVE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LH_BRANCH_STATUS]; ALL_TAC] THEN
  REWRITE_TAC[LH_COLLAPSES] THEN ASM_MESON_TAC[LH_BRANCH_STATUS]);;

let LH_PREVIEW_READBACK = prove
 (`!es k:num->A->bool v h d f n t.
    oc_sizes k /\ 0 < h /\ lh_bounded k v h d es /\
    lh_along k v d es (\u. f u IN lh_class k h /\ ~(f u IN lh_truths k)) /\
    lh_along k v d es (\u. !m. m <= n ==> t m u = lh_shade k m (f u))
    ==> lh_preview k v d es n t = lh_shade k n (lh_branch_pi k v d es f)`,
  LIST_INDUCT_TAC THENL [SIMP_TAC[LH_PREVIEW; LH_ALONG; LH_BRANCH_PI; LE_REFL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_PREVIEW] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `lh_branch_pi (k:num->A->bool) v d (CONS h t) f = lh_top k` SUBST1_TAC THENL
     [ASM_MESON_TAC[LH_BRANCH_STATUS]; ASM_SIMP_TAC[LH_SHADE_POINTS]]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_proper (k:num->A->bool) (v d h)
     (\x. lh_branch_pi k v (lh_push x d) t f)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_BRANCH_PROPER]; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)) THEN
  ASM_SIMP_TAC[LH_BRANCH_PI; NOT_SUC; PRE; LH_SHADE_PI] THEN
  AP_TERM_TAC THEN REWRITE_TAC[CONS_11] THEN MATCH_MP_TAC LH_GRAPH_CONG THEN
  GEN_TAC THEN DISCH_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[LH_BOUNDED; LH_ALONG]) THEN
  BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `h':num` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC LH_ALONG_MONO THEN
  EXISTS_TAC `\u:num->A. !m. m <= SUC j ==> t' m u = lh_shade (k:num->A->bool) m (f u)` THEN
  ASM_SIMP_TAC[] THEN MESON_TAC[ARITH_RULE `!m n. m <= n ==> m <= SUC n`]);;
