(* Keep the result law as well as membership while currying. *)
let LH_DELIVERS = new_definition
 `lh_delivers (k:num->A->bool) i t v test <=>
    t IN lh_class k i /\ v IN lh_el k t /\ test v`;;

let LH_NEXT_ARG = new_definition
 `lh_next_arg (k:num->A->bool) a check f <=>
    !x. x IN lh_el k a ==> check x (lh_app k f x)`;;

let LH_DELIVERS_STEP = prove
 (`!k:num->A->bool i j a b f check.
    oc_sizes k /\ a IN lh_class k i /\
    (!x. x IN lh_el k a ==> lh_delivers k j (b x) (f x) (check x))
    ==> lh_delivers k (lh_imax i j) (lh_pi k a b) (lh_lam k a f)
           (lh_next_arg k a check)`,
  REWRITE_TAC[LH_DELIVERS; LH_NEXT_ARG] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC LH_PI_FORM THEN ASM_SIMP_TAC[LH_TYPED];
    MATCH_MP_TAC LH_LAM_IN THEN MAP_EVERY EXISTS_TAC [`i:num`;`j:num`] THEN
    ASM_SIMP_TAC[LH_TYPED; LH_SECTION];
    SUBGOAL_THEN `lh_app (k:num->A->bool) (lh_lam k a f) x = f x` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`j:num`;`a:A`;`b:A->A`;`f:A->A`]
        LH_FUNCTION_VALUE) THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]]);;

let LH_RELTYPE_FORM = prove
 (`!k:num->A->bool i a. oc_sizes k /\ a IN lh_class k i
    ==> lh_reltype k a IN lh_class k (lh_imax i (lh_imax i (SUC 0)))`,
  SIMP_TAC[LH_RELTYPE; LH_ARROW_FORM; LH_SORT_CLASS]);;

let LH_RESPECT_FORM = prove
 (`!k:num->A->bool i a r f. oc_sizes k /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) ==> lh_respect_code k a r f IN lh_class k 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`a:A`;`r:A`;`f:A`] LH_RESPECT_TRUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[LH_PRP_LAWS]);;

let LH_MOTIVE_FORM = prove
 (`!k:num->A->bool i a r p. oc_sizes k /\ a IN lh_class k i /\
    p IN lh_el k (lh_arrow k (lh_quot k i a r) (lh_sort k 0))
    ==> !z. z IN lh_el k (lh_quot k i a r) ==> lh_app k p z IN lh_class k 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`SUC 0`;`lh_quot (k:num->A->bool) i a r`;
      `lh_sort (k:num->A->bool) 0`;`p:A`;`z:A`] LH_ARROW_OUT) THEN
  ASM_SIMP_TAC[LH_EL_POINTS; LH_SORT_CLASS; LH_QUOT_LAWS]);;

let LH_METHOD_FORM = prove
 (`!k:num->A->bool i a r p. oc_sizes k /\ a IN lh_class k i /\
    p IN lh_el k (lh_arrow k (lh_quot k i a r) (lh_sort k 0))
    ==> lh_ind_method k i a r p IN lh_class k 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP LH_MOTIVE_FORM th) THEN
    STRIP_ASSUME_TAC th) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`0`;`a:A`;
    `\x:A. lh_app (k:num->A->bool) p (lh_mk k i a r x)`] LH_PI_FORM) THEN
  ASM_SIMP_TAC[LH_TYPED; LH_MK_IN; LH_IND_METHOD; LH_IMAX]);;

let LH_LIFT_VALUE = prove
 (`!k:num->A->bool i j a r b f z. oc_sizes k /\ a IN lh_class k i /\
    b IN lh_class k j /\ f IN lh_el k (lh_arrow k a b) /\ z IN lh_el k (lh_quot k i a r)
    ==> lh_app k f (lh_rep_q k i a r z) IN lh_el k b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_ARROW_OUT THEN
  MAP_EVERY EXISTS_TAC [`i:num`;`j:num`;`a:A`] THEN ASM_SIMP_TAC[LH_REPRESENTED]);;
