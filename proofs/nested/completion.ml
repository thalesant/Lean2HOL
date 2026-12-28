(* A completion ends at a proposition code. The function at each
   preceding step is an actual section at that step's input. *)
let LH_SECTION_DROP = prove
 (`!k:num->A->bool i j a b z x.
    oc_sizes k /\ lh_typed k i j a b /\ z IN lh_el k (lh_pi k a b) /\
    x IN lh_el k a /\ ~(lh_app k z x = lh_star k)
    ==> ~(z = lh_star k) /\ TC (lh_mem k) x z /\
        TC (lh_mem k) (lh_app k z x) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`j:num`;`a:A`;`b:A->A`;`z:A`] LH_ETA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`j:num`;`a:A`;`b:A->A`;
    `lh_app (k:num->A->bool) z`] LH_SECTION_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `TC (lh_mem (k:num->A->bool))
    (lh_graph k (lh_el k a) (lh_app k z)) z` ASSUME_TAC THENL
   [UNDISCH_TAC `lh_lam (k:num->A->bool) a (lh_app k z) = z` THEN
    REWRITE_TAC[LH_LAM] THEN COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    REWRITE_TAC[LH_FN] THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`6`;
      `[a;lh_graph (k:num->A->bool) (lh_el k a) (lh_app k z)]`] LH_TAG_BELOW) THEN
    ASM_REWRITE_TAC[ALL; MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`SUC (MAX i j)`;`lh_el (k:num->A->bool) a`;
    `lh_app (k:num->A->bool) z`;`x:A`] LH_GRAPH_BELOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_MESON_TAC[LH_APP_STAR]; ALL_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TC_TRANS THEN EXISTS_TAC `lh_graph (k:num->A->bool) (lh_el k a) (lh_app k z)` THEN
  ASM_REWRITE_TAC[]);;

let LH_TO_PROP = new_recursive_definition list_RECURSION
 `(!k:num->A->bool z. lh_to_prop k z [] <=> z IN lh_class k 0) /\
  (!k z x xs. lh_to_prop k z (CONS x xs) <=>
      (?i j a b. lh_typed k i j a b /\ z IN lh_el k (lh_pi k a b) /\ x IN lh_el k a) /\
      lh_to_prop k (lh_app k z x) xs)`;;

let LH_TO_PROP_DROP = prove
 (`!xs k:num->A->bool z.
    oc_sizes k /\ lh_to_prop k z xs ==>
    ~(z = lh_star k) /\ ALL (\x. TC (lh_mem k) x z) xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_TO_PROP; ALL] THENL
   [MESON_TAC[LH_STAR_NOT_TYPE]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`lh_app (k:num->A->bool) z h`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`j:num`;`a:A`;`b:A->A`;`z:A`;`h:A`]
    LH_SECTION_DROP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[TC_TRANS]);;

(* c marks the registered positions. D a is the set of legal index
   tuples for that member, including [] when there are no indices. *)
let LH_CATALOGUE = new_definition
 `lh_catalogue (k:num->A->bool) E (c:num->bool) prefix D <=>
    (!a. c a ==> ?f us x xs. prefix a = lh_call f us (CONS x xs)) /\
    (!a t xs js. c a /\ lh_apps t xs = prefix a /\ js IN D a
       ==> lh_to_prop k (E t) (APPEND (MAP E xs) js))`;;

let LH_COMPLETION_DROP = prove
 (`!k:num->A->bool E c prefix D a t xs.
    oc_sizes k /\ lh_catalogue k E c prefix D /\ c a /\
    lh_apps t xs = prefix a /\ ~(D a = {})
    ==> ALL (\u. TC (lh_mem k) (E u) (E t)) xs`,
  REWRITE_TAC[LH_CATALOGUE; GSYM MEMBER_NOT_EMPTY] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`APPEND (MAP (E:lh_term->A) xs) (x:A list)`;
    `k:num->A->bool`;`(E:lh_term->A) t`] LH_TO_PROP_DROP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[]; SIMP_TAC[ALL_APPEND; ALL_MAP; o_DEF]]);;
