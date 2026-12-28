let LH_QUOT_VALUE = new_definition
 `lh_quot_value (k:num->A->bool) i =
       lh_lam k (lh_sort k i) (\a.
       lh_lam k (lh_reltype k a) (\r.
       lh_quot k i a r))`;;

let LH_QUOT_VALUE_FULL = prove
 (`!k:num->A->bool i. oc_sizes k
    ==> lh_delivers k (lh_imax (SUC i) (lh_imax (lh_imax i (lh_imax i (SUC 0))) (SUC i)))
      (lh_pi k (lh_sort k i) (\a.
       lh_pi k (lh_reltype k a) (\r.
       lh_sort k i)))
      (lh_quot_value k i)
      (lh_next_arg k (lh_sort k i) (\a.
       lh_next_arg k (lh_reltype k a) (\r.
       (\zout. zout = lh_quot k i a r))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_QUOT_VALUE] THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN ASM_SIMP_TAC[LH_EL_POINTS] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `r:A` THEN DISCH_TAC THEN
  REWRITE_TAC[LH_DELIVERS] THEN ASM_SIMP_TAC[LH_SORT_CLASS; LH_QUOT_LAWS; LH_EL_POINTS]);;

let LH_MK_VALUE = new_definition
 `lh_mk_value (k:num->A->bool) i =
       lh_lam k (lh_sort k i) (\a.
       lh_lam k (lh_reltype k a) (\r.
       lh_lam k a (\x.
       lh_mk k i a r x)))`;;

let LH_MK_VALUE_FULL = prove
 (`!k:num->A->bool i. oc_sizes k
    ==> lh_delivers k (lh_imax (SUC i) (lh_imax (lh_imax i (lh_imax i (SUC 0))) (lh_imax i i)))
      (lh_pi k (lh_sort k i) (\a.
       lh_pi k (lh_reltype k a) (\r.
       lh_pi k a (\x.
       lh_quot k i a r))))
      (lh_mk_value k i)
      (lh_next_arg k (lh_sort k i) (\a.
       lh_next_arg k (lh_reltype k a) (\r.
       lh_next_arg k a (\x.
       (\zout. zout = lh_mk k i a r x)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_MK_VALUE] THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN ASM_SIMP_TAC[LH_EL_POINTS] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `r:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[LH_DELIVERS] THEN ASM_SIMP_TAC[LH_QUOT_LAWS; LH_MK_IN]);;

let LH_QLIFT_VALUE = new_definition
 `lh_qlift_value (k:num->A->bool) i j =
       lh_lam k (lh_sort k i) (\a.
       lh_lam k (lh_reltype k a) (\r.
       lh_lam k (lh_sort k j) (\b.
       lh_lam k (lh_arrow k a b) (\f.
       lh_lam k (lh_respect_code k a r f) (\h.
       lh_lam k (lh_quot k i a r) (\z.
       lh_app k f (lh_rep_q k i a r z)))))))`;;

let LH_QLIFT_VALUE_FULL = prove
 (`!k:num->A->bool i j. oc_sizes k
    ==> lh_delivers k (lh_imax (SUC i) (lh_imax (lh_imax i (lh_imax i (SUC 0))) (lh_imax (SUC j) (lh_imax (lh_imax i j) (lh_imax 0 (lh_imax i j))))))
      (lh_pi k (lh_sort k i) (\a.
       lh_pi k (lh_reltype k a) (\r.
       lh_pi k (lh_sort k j) (\b.
       lh_pi k (lh_arrow k a b) (\f.
       lh_pi k (lh_respect_code k a r f) (\h.
       lh_pi k (lh_quot k i a r) (\z.
       b)))))))
      (lh_qlift_value k i j)
      (lh_next_arg k (lh_sort k i) (\a.
       lh_next_arg k (lh_reltype k a) (\r.
       lh_next_arg k (lh_sort k j) (\b.
       lh_next_arg k (lh_arrow k a b) (\f.
       lh_next_arg k (lh_respect_code k a r f) (\h.
       lh_next_arg k (lh_quot k i a r) (\z.
       (\zout. zout = lh_app k f (lh_rep_q k i a r z)))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_QLIFT_VALUE] THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN ASM_SIMP_TAC[LH_EL_POINTS] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `r:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `b:A` THEN ASM_SIMP_TAC[LH_EL_POINTS] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `f:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC LH_RESPECT_FORM THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `h:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  REWRITE_TAC[LH_DELIVERS] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_LIFT_VALUE THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]);;

let LH_QIND_VALUE = new_definition
 `lh_qind_value (k:num->A->bool) i =
       lh_lam k (lh_sort k i) (\a.
       lh_lam k (lh_reltype k a) (\r.
       lh_lam k (lh_arrow k (lh_quot k i a r) (lh_sort k 0)) (\p.
       lh_lam k (lh_ind_method k i a r p) (\g.
       lh_lam k (lh_quot k i a r) (\z.
       lh_star k)))))`;;

let LH_QIND_VALUE_FULL = prove
 (`!k:num->A->bool i. oc_sizes k
    ==> lh_delivers k (lh_imax (SUC i) (lh_imax (lh_imax i (lh_imax i (SUC 0))) (lh_imax (lh_imax i (SUC 0)) (lh_imax 0 (lh_imax i 0)))))
      (lh_pi k (lh_sort k i) (\a.
       lh_pi k (lh_reltype k a) (\r.
       lh_pi k (lh_arrow k (lh_quot k i a r) (lh_sort k 0)) (\p.
       lh_pi k (lh_ind_method k i a r p) (\g.
       lh_pi k (lh_quot k i a r) (\z.
       lh_app k p z))))))
      (lh_qind_value k i)
      (lh_next_arg k (lh_sort k i) (\a.
       lh_next_arg k (lh_reltype k a) (\r.
       lh_next_arg k (lh_arrow k (lh_quot k i a r) (lh_sort k 0)) (\p.
       lh_next_arg k (lh_ind_method k i a r p) (\g.
       lh_next_arg k (lh_quot k i a r) (\z.
       (\zout. zout = lh_star k)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_QIND_VALUE] THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN ASM_SIMP_TAC[LH_EL_POINTS] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `r:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `p:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_METHOD_FORM]; ALL_TAC] THEN
  X_GEN_TAC `g:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  REWRITE_TAC[LH_DELIVERS] THEN MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`a:A`;`r:A`;`p:A`;`g:A`] LH_IND_COMPUTE) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`a:A`;`r:A`;`p:A`] LH_MOTIVE_FORM) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[ASSUME `z IN lh_el (k:num->A->bool) (lh_quot k i a r)`]);;
