(* Inputs for the two ordinary predicate declarations are their cases
   laws. Only the proof-elimination direction is needed here. *)
let LH_IFF_CASES = new_definition
 `lh_iff_cases (k:num->A->bool) eqv <=>
    !p q. p IN lh_class k 0 /\ q IN lh_class k 0 ==>
       eqv p q IN lh_class k 0 /\
       (!h. h IN lh_el k (eqv p q)
            ==> ?f g. f IN lh_el k (lh_arrow k p q) /\ g IN lh_el k (lh_arrow k q p))`;;

let LH_IFF_EQUAL = prove
 (`!k:num->A->bool eqv p q h. oc_sizes k /\ lh_iff_cases k eqv /\
    p IN lh_class k 0 /\ q IN lh_class k 0 /\ h IN lh_el k (eqv p q) ==> p = q`,
  REWRITE_TAC[LH_IFF_CASES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:A`;`q:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `h:A` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `lh_star k IN lh_el (k:num->A->bool) p <=> lh_star k IN lh_el k q`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`0`;`0`;`p:A`;`q:A`;`f:A`;`lh_star (k:num->A->bool)`] LH_ARROW_OUT) THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`0`;`0`;`q:A`;`p:A`;`g:A`;`lh_star (k:num->A->bool)`] LH_ARROW_OUT) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_PROOF_IS_STAR];
    MP_TAC(ISPECL [`k:num->A->bool`;`p:A`] LH_PROP_CODE) THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`q:A`] LH_PROP_CODE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let LH_SOUND_EDGE = prove
 (`!k:num->A->bool i a r x y h. oc_sizes k /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ x IN lh_el k a /\ y IN lh_el k a /\
    h IN lh_el k (lh_twice k r x y) ==> lh_mk k i a r x = lh_mk k i a r y`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_MK_EQ] THEN MATCH_MP_TAC RSTC_INC THEN
  REWRITE_TAC[LH_EDGE] THEN ASM_MESON_TAC[LH_REL_APP; LH_PROOF_IS_STAR]);;

let LH_INHABITED_CASES = new_definition
 `lh_inhabited_cases (k:num->A->bool) i ne <=>
    !a. a IN lh_class k i ==> ne a IN lh_class k 0 /\
      (!h. h IN lh_el k (ne a) ==> ?x. x IN lh_el k a)`;;

let LH_PROPEXT = new_definition
 `lh_propext (k:num->A->bool) eqv =
       lh_lam k (lh_sort k 0) (\p.
       lh_lam k (lh_sort k 0) (\q.
       lh_lam k (eqv p q) (\h.
       lh_star k)))`;;

let LH_PROPEXT_FULL = prove
 (`!k:num->A->bool eqv. oc_sizes k /\ lh_iff_cases k eqv
    ==> lh_delivers k (lh_imax (SUC 0) (lh_imax (SUC 0) (lh_imax 0 0)))
      (lh_pi k (lh_sort k 0) (\p.
       lh_pi k (lh_sort k 0) (\q.
       lh_pi k (eqv p q) (\h.
       lh_prp k (p = q)))))
      (lh_propext k eqv)
      (lh_next_arg k (lh_sort k 0) (\p.
       lh_next_arg k (lh_sort k 0) (\q.
       lh_next_arg k (eqv p q) (\h.
       (\zout. zout = lh_star k)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_PROPEXT] THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `p:A` THEN ASM_SIMP_TAC[LH_EL_POINTS] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `q:A` THEN ASM_SIMP_TAC[LH_EL_POINTS] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_IFF_CASES]; ALL_TAC] THEN
  X_GEN_TAC `h:A` THEN DISCH_TAC THEN
  REWRITE_TAC[LH_DELIVERS] THEN ASM_SIMP_TAC[LH_PRP_LAWS] THEN ASM_MESON_TAC[LH_IFF_EQUAL]);;

let LH_QUOT_SOUND = new_definition
 `lh_quot_sound (k:num->A->bool) i =
       lh_lam k (lh_sort k i) (\a.
       lh_lam k (lh_reltype k a) (\r.
       lh_lam k a (\x.
       lh_lam k a (\y.
       lh_lam k (lh_twice k r x y) (\h.
       lh_star k)))))`;;

let LH_QUOT_SOUND_FULL = prove
 (`!k:num->A->bool i. oc_sizes k
    ==> lh_delivers k (lh_imax (SUC i) (lh_imax (lh_imax i (lh_imax i (SUC 0))) (lh_imax i (lh_imax i (lh_imax 0 0)))))
      (lh_pi k (lh_sort k i) (\a.
       lh_pi k (lh_reltype k a) (\r.
       lh_pi k a (\x.
       lh_pi k a (\y.
       lh_pi k (lh_twice k r x y) (\h.
       lh_prp k (lh_mk k i a r x = lh_mk k i a r y)))))))
      (lh_quot_sound k i)
      (lh_next_arg k (lh_sort k i) (\a.
       lh_next_arg k (lh_reltype k a) (\r.
       lh_next_arg k a (\x.
       lh_next_arg k a (\y.
       lh_next_arg k (lh_twice k r x y) (\h.
       (\zout. zout = lh_star k)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_QUOT_SOUND] THEN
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
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_REL_APP]; ALL_TAC] THEN
  X_GEN_TAC `h:A` THEN DISCH_TAC THEN
  REWRITE_TAC[LH_DELIVERS] THEN ASM_SIMP_TAC[LH_PRP_LAWS] THEN ASM_MESON_TAC[LH_SOUND_EDGE]);;

let LH_CHOICE = new_definition
 `lh_choice (k:num->A->bool) (i:num) (ne:A->A) =
       lh_lam k (lh_sort k i) (\a.
       lh_lam k (ne a) (\h.
       (@x. x IN lh_el k a)))`;;

let LH_CHOICE_FULL = prove
 (`!k:num->A->bool i ne. oc_sizes k /\ lh_inhabited_cases k i ne
    ==> lh_delivers k (lh_imax (SUC i) (lh_imax 0 i))
      (lh_pi k (lh_sort k i) (\a.
       lh_pi k (ne a) (\h.
       a)))
      (lh_choice k i ne)
      (lh_next_arg k (lh_sort k i) (\a.
       lh_next_arg k (ne a) (\h.
       (\zout. zout = (@x. x IN lh_el k a)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_CHOICE] THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SORT_CLASS; LH_ARROW_FORM; LH_QUOT_LAWS; LH_RELTYPE_FORM]; ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN ASM_SIMP_TAC[LH_EL_POINTS] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_INHABITED_CASES]; ALL_TAC] THEN
  X_GEN_TAC `h:A` THEN DISCH_TAC THEN
  REWRITE_TAC[LH_DELIVERS] THEN ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
  ASM_MESON_TAC[LH_INHABITED_CASES]);;
