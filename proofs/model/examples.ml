(* Boundary cases of Sections 3.1-3.2. *)
let LH_EMPTY_DOMAIN = prove
 (`!k:num->A->bool a b f h.
     oc_sizes k /\ lh_el k a = {}
     ==> lh_pi k a b = lh_top k /\ lh_pi k a b IN lh_class k h /\
         lh_el k (lh_pi k a b) = {lh_star k} /\ lh_lam k a f = lh_star k`,
  SIMP_TAC[LH_PI; LH_COLLAPSES; LH_LAM; NOT_IN_EMPTY; LH_PRP;
           LH_EL_POINTS; LH_TOP_CLASS]);;

let LH_FALSE_FIBER = prove
 (`!k:num->A->bool i j a b x.
     oc_sizes k /\ lh_typed k i j a b /\ x IN lh_el k a /\ b x = lh_bot k
     ==> ~(?f. lh_section k a b f) /\ lh_el k (lh_pi k a b) = {} /\
         (lh_collapses k a b ==> lh_pi k a b = lh_bot k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(?f. lh_section (k:num->A->bool) a b f)` ASSUME_TAC THENL
   [REWRITE_TAC[LH_SECTION] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:A->A` (MP_TAC o SPEC `x:A`)) THEN
    ASM_SIMP_TAC[LH_EL_POINTS; NOT_IN_EMPTY]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN ASM_MESON_TAC[LH_PI_MEMBER];
    DISCH_TAC THEN ASM_REWRITE_TAC[LH_PI; LH_PRP] THEN
    COND_CASES_TAC THEN ASM_MESON_TAC[LH_POINTS_DISTINCT]]);;

let LH_ARROW = new_definition
 `lh_arrow (k:num->A->bool) a t = lh_pi k a (\x. t)`;;

let LH_CONST = new_definition
 `lh_const (k:num->A->bool) a v = lh_lam k a (\x. v)`;;

let LH_ARROW_FORM = prove
 (`!k:num->A->bool i j a t.
     oc_sizes k /\ a IN lh_class k i /\ t IN lh_class k j
     ==> lh_arrow k a t IN lh_class k (lh_imax i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_ARROW] THEN
  MATCH_MP_TAC LH_PI_FORM THEN ASM_REWRITE_TAC[LH_TYPED]);;

let LH_CONST_MAP = prove
 (`!k:num->A->bool i j a t v.
     oc_sizes k /\ a IN lh_class k i /\ t IN lh_class k j /\ v IN lh_el k t
     ==> lh_const k a v IN lh_el k (lh_arrow k a t) /\
         (!x. x IN lh_el k a ==> lh_app k (lh_const k a v) x = v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_ARROW; LH_CONST] THEN
  MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `j:num`; `a:A`; `\x:A. t:A`;
                `\x:A. v:A`] LH_BETA) THEN
  ASM_REWRITE_TAC[LH_TYPED; LH_SECTION] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LH_LAM_IN THEN MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN
  ASM_REWRITE_TAC[LH_TYPED; LH_SECTION]);;

let LH_ARROW_OUT = prove
 (`!k:num->A->bool i j a t z x.
     oc_sizes k /\ a IN lh_class k i /\ t IN lh_class k j /\
     z IN lh_el k (lh_arrow k a t) /\ x IN lh_el k a
     ==> lh_app k z x IN lh_el k t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `j:num`; `a:A`; `\x:A. t:A`; `z:A`; `x:A`]
               LH_APP_IN) THEN ASM_REWRITE_TAC[LH_TYPED; GSYM LH_ARROW]);;

let LH_PROP_RETURN = prove
 (`!k:num->A->bool i a x v.
     oc_sizes k /\ a IN lh_class k i /\ x IN lh_el k a /\ v IN lh_class k 0
     ==> lh_const k a v IN lh_el k (lh_arrow k a (lh_sort k 0)) /\
         lh_app k (lh_const k a v) x = v /\ ~(lh_const k a v = lh_star k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `SUC 0`; `a:A`;
                `lh_sort (k:num->A->bool) 0`; `v:A`] LH_CONST_MAP) THEN
  ASM_SIMP_TAC[LH_SORT_CLASS; LH_EL_POINTS] THEN
  ASM_MESON_TAC[LH_APP_STAR; LH_STAR_NOT_TYPE]);;

(* Section 3.3. The role of Nat is parametric. These proofs apply to
   any inhabited type at the indicated level, in particular to Nat
   once the numerical declarations have been interpreted. *)
let LH_SORT_OVERLAP = prove
 (`!k:num->A->bool n.
     oc_sizes k /\ n IN lh_class k 1 /\ ~(n IN lh_truths k)
     ==> lh_arrow k (lh_top k) n IN lh_class k 1 /\
         lh_arrow k (lh_top k) n IN lh_class k 2 /\
         lh_label k (lh_arrow k (lh_top k) n) = 5 /\
         (!v. v IN lh_el k n
              ==> lh_const k (lh_top k) v IN lh_el k (lh_arrow k (lh_top k) n) /\
                  lh_app k (lh_const k (lh_top k) v) (lh_star k) = v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. lh_arrow k (lh_top (k:num->A->bool)) n IN lh_class k (lh_imax i 1)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LH_ARROW_FORM; LH_TOP_CLASS]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (fun i -> MP_TAC(SPEC i th)) [`1`; `2`]) THEN
  REWRITE_TAC[LH_IMAX] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_ARROW] THEN MATCH_MP_TAC LH_PI_LABEL THEN
    ASM_SIMP_TAC[LH_PROPER; LH_TYPED; LH_TOP_CLASS; LH_COLLAPSES; LH_EL_POINTS;
                 IN_SING] THEN ASM_MESON_TAC[];
    X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:num->A->bool`; `0`; `1`; `lh_top (k:num->A->bool)`; `n:A`; `v:A`]
                 LH_CONST_MAP) THEN
    ASM_SIMP_TAC[LH_TOP_CLASS; LH_EL_POINTS; IN_SING] THEN MESON_TAC[]]);;

let LH_CONST_SORT = prove
 (`!k:num->A->bool i j a v.
     oc_sizes k /\ a IN lh_class k i /\ v IN lh_class k j
     ==> lh_const k a v IN lh_el k (lh_arrow k a (lh_sort k j)) /\
         (!x. x IN lh_el k a ==> lh_app k (lh_const k a v) x = v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `SUC j`; `a:A`;
                `lh_sort (k:num->A->bool) j`; `v:A`] LH_CONST_MAP) THEN
  ASM_SIMP_TAC[LH_SORT_CLASS; LH_EL_POINTS]);;

let LH_OVERLAP = prove
 (`!k:num->A->bool i a x.
     oc_sizes k /\ a IN lh_class k i /\ x IN lh_el k a
     ==> lh_const k a (lh_top k) IN lh_el k (lh_arrow k a (lh_sort k 1)) /\
         lh_const k a (lh_top k) IN lh_el k (lh_arrow k a (lh_sort k 2)) /\
         lh_const k a (lh_sort k 0) IN lh_el k (lh_arrow k a (lh_sort k 1)) /\
         ~(lh_const k a (lh_sort k 0) IN lh_el k (lh_arrow k a (lh_sort k 2))) /\
         ~(lh_el k (lh_arrow k a (lh_sort k 1)) = lh_el k (lh_arrow k a (lh_sort k 2))) /\
         ~(lh_arrow k a (lh_sort k 1) = lh_arrow k a (lh_sort k 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_sort (k:num->A->bool) 0 IN lh_class k 1 /\
                ~(lh_sort k 0 IN lh_class k 2)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LH_SORT_CLASS] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `lh_const k a (lh_sort (k:num->A->bool) 0)
                 IN lh_el k (lh_arrow k a (lh_sort k 1)) /\
               lh_app k (lh_const k a (lh_sort k 0)) x = lh_sort k 0`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_CONST_SORT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(lh_const k a (lh_sort (k:num->A->bool) 0)
                   IN lh_el k (lh_arrow k a (lh_sort k 2)))` ASSUME_TAC THENL
   [DISCH_TAC THEN MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `SUC 2`; `a:A`;
      `lh_sort (k:num->A->bool) 2`; `lh_const k a (lh_sort (k:num->A->bool) 0)`; `x:A`]
       LH_ARROW_OUT) THEN ASM_SIMP_TAC[LH_SORT_CLASS; LH_EL_POINTS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_CONST_SORT; LH_TOP_CLASS];
    ASM_MESON_TAC[LH_CONST_SORT; LH_TOP_CLASS];
    ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

(* A closed witness without any primitive data declarations. Take
   a = Sort 0, inhabited by true, and the two sorts above it. *)
let LH_CLOSED_OVERLAP = prove
 (`!k:num->A->bool. oc_sizes k
     ==> ?p q z w. p IN lh_class k 2 /\ q IN lh_class k 3 /\ ~(p = q) /\
                   z IN lh_el k p /\ z IN lh_el k q /\
                   w IN lh_el k p /\ ~(w IN lh_el k q)`,
  GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`lh_arrow k (lh_sort (k:num->A->bool) 0) (lh_sort k 1)`;
                        `lh_arrow k (lh_sort (k:num->A->bool) 0) (lh_sort k 2)`;
                        `lh_const k (lh_sort (k:num->A->bool) 0) (lh_top k)`;
                        `lh_const k (lh_sort (k:num->A->bool) 0) (lh_sort k 0)`] THEN
  MP_TAC(SPECL [`k:num->A->bool`; `1`; `lh_sort (k:num->A->bool) 0`;
                `lh_top (k:num->A->bool)`] LH_OVERLAP) THEN
  MAP_EVERY (fun m -> MP_TAC(SPECL [`k:num->A->bool`; `1`; mk_comb(`SUC`,m);
    `lh_sort (k:num->A->bool) 0`; mk_comb(`lh_sort (k:num->A->bool)`,m)] LH_ARROW_FORM))
    [`1`; `2`] THEN
  ASM_SIMP_TAC[LH_SORT_CLASS; LH_EL_POINTS; LH_TOP_CLASS; LH_IMAX] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

(* Two different empty data types as targets still give distinct
   products on an inhabited domain. As domains they both collapse. *)
let LH_EMPTY_TARGET = prove
 (`!k:num->A->bool i j a t x.
     oc_sizes k /\ a IN lh_class k i /\ t IN lh_class k j /\
     x IN lh_el k a /\ lh_el k t = {} /\ ~(t IN lh_truths k)
     ==> lh_el k (lh_arrow k a t) = {} /\ lh_proper k a (\y. t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN X_GEN_TAC `z:A` THEN
    DISCH_TAC THEN MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `j:num`; `a:A`;
                                 `t:A`; `z:A`; `x:A`] LH_ARROW_OUT) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY];
    REWRITE_TAC[LH_PROPER; LH_TYPED; LH_COLLAPSES] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]]]);;

let LH_TWO_EMPTY_PRODUCTS = prove
 (`!k:num->A->bool i j a t u x b.
     oc_sizes k /\ a IN lh_class k i /\ x IN lh_el k a /\
     t IN lh_class k j /\ u IN lh_class k j /\ ~(t = u) /\
     lh_el k t = {} /\ lh_el k u = {} /\ ~(t IN lh_truths k) /\ ~(u IN lh_truths k)
     ==> ~(lh_arrow k a t = lh_arrow k a u) /\
         lh_el k (lh_arrow k a t) = {} /\ lh_el k (lh_arrow k a u) = {} /\
         lh_pi k t b = lh_top k /\ lh_pi k u b = lh_top k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `j:num`;
                                     `a:A`; v; `x:A`] LH_EMPTY_TARGET))
            [`t:A`; `u:A`] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LH_ARROW; LH_PI_EQ] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[LH_EMPTY_DOMAIN]]);;
