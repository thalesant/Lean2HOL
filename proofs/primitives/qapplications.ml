(* Read the checked applications of the curried values. *)
let LH_MK_AT = prove
 (`!k:num->A->bool i a r x. oc_sizes k /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ x IN lh_el k a ==>
    lh_app k (lh_twice k (lh_mk_value k i) a r) x = lh_mk k i a r x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`] LH_MK_VALUE_FULL) THEN
  ASM_SIMP_TAC[LH_DELIVERS; LH_NEXT_ARG; LH_EL_POINTS; LH_TWICE] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `r:A`) THEN ASM_SIMP_TAC[]);;

let LH_IND_AT = prove
 (`!k:num->A->bool i a r p g x. oc_sizes k /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ x IN lh_el k a /\
    p IN lh_el k (lh_arrow k (lh_quot k i a r) (lh_sort k 0)) /\
    g IN lh_el k (lh_ind_method k i a r p)
    ==> lh_app k (lh_twice k (lh_twice k (lh_qind_value k i) a r) p g)
                 (lh_app k (lh_twice k (lh_mk_value k i) a r) x) = lh_app k g x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_MK_AT] THEN REWRITE_TAC[LH_TWICE] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`a:A`;`r:A`;`p:A`;`g:A`] LH_IND_COMPUTE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    GEN_REWRITE_TAC RAND_CONV [GSYM(MATCH_MP (SPEC `x:A` (CONJUNCT2 th))
      (ASSUME `x IN lh_el (k:num->A->bool) a`))]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`] LH_QIND_VALUE_FULL) THEN
  ASM_SIMP_TAC[LH_DELIVERS; LH_NEXT_ARG; LH_EL_POINTS] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MAP_EVERY (fun x -> DISCH_THEN(MP_TAC o SPEC x) THEN ASM_SIMP_TAC[LH_MK_IN])
    [`a:A`;`r:A`;`p:A`;`g:A`;`lh_mk (k:num->A->bool) i a r x`]);;

let LH_LIFT_AT = prove
 (`!k:num->A->bool i j a r b f h x. oc_sizes k /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ x IN lh_el k a /\ b IN lh_class k j /\
    f IN lh_el k (lh_arrow k a b) /\ h IN lh_el k (lh_respect_code k a r f)
    ==> lh_twice k (lh_twice k (lh_twice k (lh_qlift_value k i j) a r) b f) h
                 (lh_app k (lh_twice k (lh_mk_value k i) a r) x) = lh_app k f x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_MK_AT] THEN REWRITE_TAC[LH_TWICE] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`j:num`] LH_QLIFT_VALUE_FULL) THEN
  ASM_SIMP_TAC[LH_DELIVERS; LH_NEXT_ARG; LH_EL_POINTS] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MAP_EVERY (fun x -> DISCH_THEN(MP_TAC o SPEC x) THEN ASM_SIMP_TAC[LH_MK_IN])
    [`a:A`;`r:A`;`b:A`;`f:A`;`h:A`;`lh_mk (k:num->A->bool) i a r x`] THEN
  DISCH_THEN SUBST1_TAC THEN MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`a:A`;`r:A`;`f:A`;`h:A`] LH_LIFT_COMPUTE) THEN ASM_SIMP_TAC[]);;
