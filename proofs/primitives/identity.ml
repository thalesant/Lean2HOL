(* Proposition codes, including the possibly empty domain of a product. *)
let LH_PRP_LAWS = prove
 (`!k:num->A->bool. oc_sizes k ==>
     (!b. lh_prp k b IN lh_class k 0) /\
     (!b z. z IN lh_el k (lh_prp k b) <=> b /\ z = lh_star k) /\
     (!b. lh_prp k b = lh_top k <=> b)`,
  REWRITE_TAC[LH_PRP; LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[LH_EL_POINTS; NOT_IN_EMPTY; IN_SING; LH_POINTS_DISTINCT]);;

let LH_PROP_CODE = prove
 (`!k:num->A->bool a. oc_sizes k /\ a IN lh_class k 0
     ==> a = lh_prp k (lh_star k IN lh_el k a)`,
  REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_EL_POINTS; NOT_IN_EMPTY; IN_SING; LH_PRP]);;

let LH_IDENTITY = prove
 (`!k:num->A->bool a x id.
    oc_sizes k /\ x IN lh_el k a /\
    (!y. y IN lh_el k a ==> id y IN lh_class k 0) /\
    lh_star k IN lh_el k (id x) /\
    (!y p. y IN lh_el k a /\ p IN lh_el k (id y) ==> y = x)
    ==> !y. y IN lh_el k a ==> id y = lh_prp k (x = y)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `lh_prp (k:num->A->bool) (lh_star k IN lh_el k (id (y:A)))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC LH_PROP_CODE THEN ASM_SIMP_TAC[]; AP_TERM_TAC THEN ASM_MESON_TAC[]]);;

let LH_ALL_CODE = prove
 (`!k:num->A->bool a p.
    oc_sizes k ==> lh_pi k a (\x. lh_prp k (p x)) =
                    lh_prp k (!x. x IN lh_el k a ==> p x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lh_collapses (k:num->A->bool) a (\x. lh_prp k (p x))` ASSUME_TAC THENL
   [REWRITE_TAC[LH_COLLAPSES; GSYM LH_CLASS_ZERO] THEN ASM_SIMP_TAC[LH_PRP_LAWS];
    ASM_SIMP_TAC[LH_PI; LH_PRP_LAWS]]);;

let LH_IMPLIES_CODE = prove
 (`!k:num->A->bool p q. oc_sizes k /\ p IN lh_class k 0
    ==> lh_arrow k p (lh_prp k q) =
        lh_prp k (lh_star k IN lh_el k p ==> q)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_ARROW; LH_ALL_CODE] THEN
  AP_TERM_TAC THEN ASM_MESON_TAC[LH_PROOF_IS_STAR]);;

let LH_FUNCTION_VALUE = prove
 (`!k:num->A->bool i j a b f.
    oc_sizes k /\ a IN lh_class k i /\
    (!x. x IN lh_el k a ==> b x IN lh_class k j /\ f x IN lh_el k (b x))
    ==> lh_pi k a b IN lh_class k (lh_imax i j) /\
        lh_lam k a f IN lh_el k (lh_pi k a b) /\
        (!x. x IN lh_el k a ==> lh_app k (lh_lam k a f) x = f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_typed (k:num->A->bool) i j a b /\ lh_section k a b f`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LH_TYPED; LH_SECTION];
    ASM_MESON_TAC[LH_PI_FORM; LH_LAM_IN; LH_BETA]]);;

let LH_ARROW_EXT = prove
 (`!k:num->A->bool i j a b z w.
     oc_sizes k /\ a IN lh_class k i /\ b IN lh_class k j /\
     z IN lh_el k (lh_arrow k a b) /\ w IN lh_el k (lh_arrow k a b)
     ==> (z = w <=> !x. x IN lh_el k a ==> lh_app k z x = lh_app k w x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_ARROW] THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_FUN_EXT THEN MAP_EVERY EXISTS_TAC [`i:num`;`j:num`;`\x:A. b:A`] THEN
  ASM_REWRITE_TAC[LH_TYPED]);;
