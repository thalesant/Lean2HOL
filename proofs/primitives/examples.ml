(* An actual two-point carrier at level one, not just a conditional
   separation assertion about a pair of unconstructed relations. *)
let LH_SINGLE_EDGE = prove
 (`!k:num->A->bool i a u v. oc_sizes k /\ a IN lh_class k i /\
    u IN lh_el k a /\ v IN lh_el k a ==>
    ?r. r IN lh_el k (lh_reltype k a) /\ (!x y. lh_edge k a r x y <=> x = u /\ y = v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `lh_lam (k:num->A->bool) a (\x. lh_lam k a (\y. lh_prp k (x = u /\ y = v)))` THEN
  SUBGOAL_THEN `lh_delivers (k:num->A->bool) (lh_imax i (lh_imax i (SUC 0)))
      (lh_reltype k a) (lh_lam k a (\x. lh_lam k a (\y. lh_prp k (x = u /\ y = v))))
      (lh_next_arg k a (\x. lh_next_arg k a (\y p. p = lh_prp k (x = u /\ y = v))))`
    MP_TAC THENL
   [REWRITE_TAC[LH_RELTYPE; LH_ARROW] THEN
    MATCH_MP_TAC LH_DELIVERS_STEP THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LH_DELIVERS_STEP THEN ASM_SIMP_TAC[LH_DELIVERS; LH_SORT_CLASS; LH_EL_POINTS; LH_PRP_LAWS];
    REWRITE_TAC[LH_DELIVERS; LH_NEXT_ARG; LH_EDGE; LH_TWICE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    ASM_CASES_TAC `x IN lh_el (k:num->A->bool) a` THEN
    ASM_CASES_TAC `y IN lh_el (k:num->A->bool) a` THEN ASM_SIMP_TAC[LH_PRP_LAWS] THEN
    ASM_MESON_TAC[]]);;

let LH_REVERSED_EXAMPLE = prove
 (`!k:num->A->bool. oc_sizes k ==> ?r s.
    r IN lh_el k (lh_reltype k (lh_sort k 0)) /\
    s IN lh_el k (lh_reltype k (lh_sort k 0)) /\
    RSTC (lh_edge k (lh_sort k 0) r) = RSTC (lh_edge k (lh_sort k 0) s) /\
    ~(lh_quot k 1 (lh_sort k 0) r = lh_quot k 1 (lh_sort k 0) s) /\
    DISJOINT (lh_el k (lh_quot k 1 (lh_sort k 0) r))
             (lh_el k (lh_quot k 1 (lh_sort k 0) s))`,
  REPEAT STRIP_TAC THEN
  let edge a b = ISPECL [`k:num->A->bool`;`1`;`lh_sort (k:num->A->bool) 0`;a;b] LH_SINGLE_EDGE in
  let u = `lh_bot (k:num->A->bool)` and v = `lh_top (k:num->A->bool)` in
  MP_TAC(edge v u) THEN MP_TAC(edge u v) THEN
  ASM_SIMP_TAC[LH_EL_POINTS; LH_SORT_CLASS; LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`r:A`;`s:A`] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`1`;`lh_sort (k:num->A->bool) 0`;`r:A`;`s:A`;u;v] LH_REVERSED) THEN
  ASM_SIMP_TAC[LH_EL_POINTS; LH_SORT_CLASS; LH_CLASS_ZERO; LH_TRUTHS;
    LH_POINTS_DISTINCT; IN_INSERT; ARITH] THEN MESON_TAC[]);;

let LH_OPEN_GUARD = prove
 (`!e p g u. lh_suc_pat e p g (lh_apply (lh_sym e lh_r_s) u) u <=>
              lh_has p g u (lh_sym e lh_r_nat)`,
  REWRITE_TAC[LH_SUC_PAT; LH_TERM_DISTINCT]);;

(* Reflection is the second field of a decision. The two proof
   arguments in a dependent conditional are forced on the taken branch. *)
let LH_DECISION = prove
 (`!k:num->A->bool p b h yes:A->B no:A->B.
    oc_sizes k /\ h IN lh_el k (lh_prp k (if b then p else ~p)) ==>
    (b <=> p) /\ (if b then yes h else no h) =
                 (if p then yes (lh_star k) else no (lh_star k))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `b:bool` THEN ASM_CASES_TAC `p:bool` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[LH_PRP_LAWS]);;

let LH_INSTANCE_PROJECTION = prove
 (`!k:num->A->bool op x y. oc_sizes k /\ lh_valid k op ==>
    lh_twice k (lh_proj k (lh_tuple k [op]) 0) x y = lh_twice k op x y`,
  SIMP_TAC[LH_PROJ_TUPLE; ALL; LENGTH; LT; EL; HD]);;
