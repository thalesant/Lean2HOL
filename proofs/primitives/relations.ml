(* Close only the edges with two legal endpoints. Keep the generating
   set of ordered pairs as a separate field of the quotient. *)
let LH_TWICE = new_definition
 `lh_twice (k:num->A->bool) f x y = lh_app k (lh_app k f x) y`;;

let LH_RELTYPE = new_definition
 `lh_reltype (k:num->A->bool) a = lh_arrow k a (lh_arrow k a (lh_sort k 0))`;;

let LH_EDGE = new_definition
 `lh_edge (k:num->A->bool) a r x y <=>
    x IN lh_el k a /\ y IN lh_el k a /\ lh_star k IN lh_el k (lh_twice k r x y)`;;

let LH_EDGES = new_definition
 `lh_edges (k:num->A->bool) a r =
    {p | ?x y. lh_edge k a r x y /\ p = lh_pair k x y}`;;

let LH_ORBIT = new_definition
 `lh_orbit (k:num->A->bool) a r x =
    {y | y IN lh_el k a /\ RSTC (lh_edge k a r) x y}`;;

let LH_ORBIT_EQ = prove
 (`!k:num->A->bool a r x y. y IN lh_el k a
    ==> (lh_orbit k a r x = lh_orbit k a r y <=> RSTC (lh_edge k a r) x y)`,
  REWRITE_TAC[LH_ORBIT; EXTENSION; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `y:A`) THEN ASM_SIMP_TAC[RSTC_REFL];
    MESON_TAC[RSTC_SYM; RSTC_TRANS]]);;

let LH_REL_APP = prove
 (`!k:num->A->bool i a r.
    oc_sizes k /\ a IN lh_class k i /\ r IN lh_el k (lh_reltype k a)
    ==> !x y. x IN lh_el k a /\ y IN lh_el k a ==> lh_twice k r x y IN lh_class k 0`,
  REWRITE_TAC[LH_RELTYPE; LH_TWICE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lh_sort (k:num->A->bool) 0 IN lh_class k (SUC 0)` ASSUME_TAC THENL
    [ASM_SIMP_TAC[LH_SORT_CLASS]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_arrow (k:num->A->bool) a (lh_sort k 0) IN lh_class k (lh_imax i (SUC 0))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LH_ARROW_FORM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`SUC 0`;`a:A`;`lh_sort (k:num->A->bool) 0`;
    `lh_app (k:num->A->bool) r x`;`y:A`] LH_ARROW_OUT) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`lh_imax i (SUC 0)`;`a:A`;
    `lh_arrow (k:num->A->bool) a (lh_sort k 0)`;`r:A`;`x:A`] LH_ARROW_OUT) THEN
  ASM_SIMP_TAC[LH_EL_POINTS]);;

let LH_EDGE_READ = prove
 (`!k:num->A->bool i a r x y. oc_sizes k /\ 0 < i /\ a IN lh_class k i /\
    x IN lh_el k a /\ y IN lh_el k a
    ==> (lh_pair k x y IN lh_edges k a r <=> lh_edge k a r x y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!t. t IN lh_el (k:num->A->bool) a ==> lh_valid k t` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_EL_SMALL; LH_SMALL_IN; LH_STAGE_VALID]; ALL_TAC] THEN
  REWRITE_TAC[LH_EDGES; IN_ELIM_THM] THEN EQ_TAC THENL
   [REWRITE_TAC[LH_EDGE] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`x:A`;`y:A`;`x':A`;`y':A`] LH_PAIR_EQ) THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; MESON_TAC[]]);;

let LH_EDGE_EXT = prove
 (`!k:num->A->bool i a r s. oc_sizes k /\ 0 < i /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ s IN lh_el k (lh_reltype k a)
    ==> (lh_edges k a r = lh_edges k a s <=> r = s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL [DISCH_TAC; SIMP_TAC[]] THEN
  SUBGOAL_THEN `!x y. x IN lh_el (k:num->A->bool) a /\ y IN lh_el k a
       ==> (lh_edge k a r x y <=> lh_edge k a s x y)` MP_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_EDGE_READ]; REWRITE_TAC[LH_EDGE] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `lh_sort (k:num->A->bool) 0 IN lh_class k (SUC 0)` ASSUME_TAC THENL
    [ASM_SIMP_TAC[LH_SORT_CLASS]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_arrow (k:num->A->bool) a (lh_sort k 0) IN lh_class k (lh_imax i (SUC 0))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LH_ARROW_FORM]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. t IN lh_el (k:num->A->bool) (lh_reltype k a)
    ==> !x. x IN lh_el k a ==> lh_app k t x IN lh_el k (lh_arrow k a (lh_sort k 0))`
    ASSUME_TAC THENL
   [REWRITE_TAC[LH_RELTYPE] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`lh_imax i (SUC 0)`;`a:A`;
       `lh_arrow (k:num->A->bool) a (lh_sort k 0)`;`t:A`;`x:A`] LH_ARROW_OUT) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN lh_el (k:num->A->bool) a /\ y IN lh_el k a
     ==> lh_twice k r x y = lh_twice k s x y` MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `lh_prp (k:num->A->bool) (lh_star k IN lh_el k (lh_twice k r x y))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC LH_PROP_CODE THEN ASM_MESON_TAC[LH_REL_APP]; ALL_TAC] THEN
    SUBGOAL_THEN `lh_star k IN lh_el (k:num->A->bool) (lh_twice k r x y) <=>
                  lh_star k IN lh_el k (lh_twice k s x y)` SUBST1_TAC THENL
      [ASM_MESON_TAC[]; CONV_TAC SYM_CONV THEN MATCH_MP_TAC LH_PROP_CODE THEN ASM_MESON_TAC[LH_REL_APP]];
    REWRITE_TAC[LH_TWICE] THEN DISCH_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_RELTYPE]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`lh_imax i (SUC 0)`;`a:A`;
     `lh_arrow (k:num->A->bool) a (lh_sort k 0)`;`r:A`;`s:A`] LH_ARROW_EXT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`SUC 0`;`a:A`;`lh_sort (k:num->A->bool) 0`;
     `lh_app (k:num->A->bool) r x`;`lh_app (k:num->A->bool) s x`] LH_ARROW_EXT) THEN
  ASM_SIMP_TAC[]);;
