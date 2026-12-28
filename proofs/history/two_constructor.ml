(* The family and all operations below are semantic values. *)
let LH_TWO_NODE = new_definition
 `lh_two_node (k:num->A->bool) D a b =
    lh_make k (SUC 0) (lh_run_args k D [a;b]) 0 [a;b]`;;

let LH_TWO_CTOR = new_definition
 `lh_two_ctor (k:num->A->bool) D = lh_two_lam k (lh_two_node k D)`;;

let LH_TWO_NODE_LAWS = prove
 (`!k:num->A->bool D. lh_two_fibres k D ==>
    !a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
       lh_run_args k D [a;b] IN lh_class k (SUC 0) /\
       (!z. z IN lh_el k (lh_run_args k D [a;b]) <=> z = lh_two_node k D a b) /\
       lh_public_node k (lh_two_node k D a b) 0 0 [a;b] /\
       lh_select_field k 0 (lh_two_node k D a b) = a /\
       lh_select_field k 1 (lh_two_node k D a b) = b`,
  REWRITE_TAC[LH_TWO_FIBRES; LH_TWO_NODE; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_SING]);;

let LH_TWO_CTOR_LAWS = prove
 (`!k:num->A->bool D. oc_sizes k /\ lh_two_fibres k D ==>
    lh_two_pi k (\a b. lh_run_args k D [a;b]) IN lh_class k (SUC 0) /\
    lh_two_ctor k D IN lh_el k (lh_two_pi k (\a b. lh_run_args k D [a;b])) /\
    (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
        lh_run_args k (lh_two_ctor k D) [a;b] = lh_two_node k D a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_TWO_CTOR] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`SUC 0`;
    `\a b:A. lh_run_args k D [a;b]`] LH_TWO_BIND) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_TWO_NODE_LAWS) THEN
  ASM_SIMP_TAC[LT_0]);;

let LH_TWO_OVER = new_definition
 `lh_two_over (k:num->A->bool) D B =
    lh_two_pi k (\a b. lh_pi k (lh_run_args k D [a;b]) (B a b))`;;

let LH_TWO_ABS = new_definition
 `lh_two_abs (k:num->A->bool) D f =
    lh_two_lam k (\a b. lh_lam k (lh_run_args k D [a;b]) (f a b))`;;

let LH_TWO_DEPENDENT = prove
 (`!k:num->A->bool D j B.
    oc_sizes k /\ lh_two_fibres k D /\ 0 < j /\
    (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
           B a b (lh_two_node k D a b) IN lh_class k j)
    ==> lh_two_over k D B IN lh_class k j /\
        (!z a b. z IN lh_el k (lh_two_over k D B) /\
              a IN lh_class k 0 /\ b IN lh_class k 0
         ==> lh_run_args k z [a;b;lh_two_node k D a b] IN
             lh_el k (B a b (lh_two_node k D a b))) /\
        (!f. (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
              f a b (lh_two_node k D a b) IN lh_el k (B a b (lh_two_node k D a b)))
         ==> lh_two_abs k D f IN lh_el k (lh_two_over k D B) /\
             (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
              lh_run_args k (lh_two_abs k D f) [a;b;lh_two_node k D a b] =
              f a b (lh_two_node k D a b)))`,
  REWRITE_TAC[LH_TWO_OVER; LH_TWO_ABS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_TWO_NODE_LAWS) THEN
  let rule = ISPECL [`k:num->A->bool`;`SUC 0`;`j:num`;
    `lh_run_args (k:num->A->bool) D [a;b]`;`(B:A->A->A->A) a b`] LH_BIND_LAWS in
  let rule = GENL [`a:A`;`b:A`] (SIMP_RULE[LH_IMAX; ASSUME `0 < j`;
    ARITH_RULE `0 < j ==> ~(j = 0) /\ MAX (SUC 0) j = j`] rule) in
  let use = MP_TAC(SPECL [`a:A`;`b:A`] rule) THEN
    ASM_SIMP_TAC[FORALL_UNWIND_THM2; FORALL_UNWIND_THM1] in
  MP_TAC(ISPECL [`k:num->A->bool`;`j:num`;
    `\a b:A. lh_pi k (lh_run_args k D [a;b]) (B a b)`] LH_TWO_BIND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN use;
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE)] THEN
  REWRITE_TAC[REWRITE_RULE[APPEND] (ISPECL [`[a:A;b]`;`k:num->A->bool`;
    `z:A`;`[v:A]`] LH_RUN_APPEND);
    REWRITE_CONV[LH_RUN_ARGS] `lh_run_args (k:num->A->bool) z [v]`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN use THEN
    DISCH_THEN(MP_TAC o SPECL [`lh_run_args (k:num->A->bool) z [a;b]`;
      `lh_two_node (k:num->A->bool) D a b`] o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `f:A->A->A->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `\a b:A. lh_lam k (lh_run_args k D [a;b]) (f a b)`) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN use;
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN use]]);;
