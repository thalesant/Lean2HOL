(* One method, no children. Its codomain depends on the actual node. *)
let LH_TWO_MOT = new_definition
 `lh_two_mot (k:num->A->bool) D =
    lh_two_over k D (\a b z. lh_sort k (SUC 0))`;;

let LH_TWO_BRANCH = new_definition
 `lh_two_branch (k:num->A->bool) D m =
    lh_two_pi k (\a b. lh_run_args k m [a;b;lh_two_node k D a b])`;;

let LH_TWO_TARGET = new_definition
 `lh_two_target (k:num->A->bool) D m =
    lh_two_over k D (\a b z. lh_run_args k m [a;b;z])`;;

let LH_TWO_ANSWER = new_definition
 `lh_two_answer (k:num->A->bool) D f =
    lh_two_abs k D (\a b z. lh_run_args k f [a;b])`;;

let LH_TWO_MOT_LAWS = prove
 (`!k:num->A->bool D. oc_sizes k /\ lh_two_fibres k D ==>
    lh_two_mot k D IN lh_class k (SUC(SUC 0)) /\
    (!m a b. m IN lh_el k (lh_two_mot k D) /\ a IN lh_class k 0 /\ b IN lh_class k 0
       ==> lh_run_args k m [a;b;lh_two_node k D a b] IN lh_class k (SUC 0)) /\
    lh_two_abs k D (\a b z. lh_sort k 0) IN lh_el k (lh_two_mot k D) /\
    (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
      lh_run_args k (lh_two_abs k D (\x y z. lh_sort k 0))
         [a;b;lh_two_node k D a b] = lh_sort k 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_TWO_MOT] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`D:A`;`SUC(SUC 0)`;
    `\a:A b:A z:A. lh_sort (k:num->A->bool) (SUC 0)`] LH_TWO_DEPENDENT) THEN
  ASM_SIMP_TAC[LT_0; LH_SORT_CLASS; LH_EL_POINTS]);;

let LH_TWO_ANSWER_LAWS = prove
 (`!k:num->A->bool D m.
    oc_sizes k /\ lh_two_fibres k D /\ m IN lh_el k (lh_two_mot k D)
    ==> lh_two_branch k D m IN lh_class k (SUC 0) /\
        lh_two_target k D m IN lh_class k (SUC 0) /\
        (!f. f IN lh_el k (lh_two_branch k D m) ==>
             lh_two_answer k D f IN lh_el k (lh_two_target k D m) /\
             (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
               lh_run_args k (lh_two_answer k D f) [a;b;lh_two_node k D a b] =
               lh_run_args k f [a;b]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`;`D:A`] LH_TWO_MOT_LAWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[LH_TWO_BRANCH; LH_TWO_TARGET; LH_TWO_ANSWER] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`SUC 0`;
    `\a b:A. lh_run_args k m [a;b;lh_two_node k D a b]`] LH_TWO_BIND) THEN
  ASM_SIMP_TAC[LT_0] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`D:A`;`SUC 0`;
    `\a b z:A. lh_run_args k m [a;b;z]`] LH_TWO_DEPENDENT) THEN
  ASM_SIMP_TAC[LT_0]);;

let LH_TWO_AFTER = new_definition
 `lh_two_after (k:num->A->bool) D m =
    lh_pi k (lh_two_branch k D m) (\f. lh_two_target k D m)`;;

let LH_TWO_PEER_TYPE = new_definition
 `lh_two_peer_type (k:num->A->bool) D =
    lh_pi k (lh_two_mot k D) (lh_two_after k D)`;;

let LH_TWO_AFTER_VALUE = new_definition
 `lh_two_after_value (k:num->A->bool) D m =
    lh_lam k (lh_two_branch k D m) (lh_two_answer k D)`;;

let LH_TWO_PEER = new_definition
 `lh_two_peer (k:num->A->bool) D =
    lh_lam k (lh_two_mot k D) (lh_two_after_value k D)`;;

let LH_TWO_AFTER_LAWS = prove
 (`!k:num->A->bool D m.
    oc_sizes k /\ lh_two_fibres k D /\ m IN lh_el k (lh_two_mot k D)
    ==> lh_two_after k D m IN lh_class k (SUC 0) /\
        lh_two_after_value k D m IN lh_el k (lh_two_after k D m) /\
        (!f. f IN lh_el k (lh_two_branch k D m) ==>
             lh_app k (lh_two_after_value k D m) f = lh_two_answer k D f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_TWO_AFTER; LH_TWO_AFTER_VALUE] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`SUC 0`;`SUC 0`;
    `lh_two_branch (k:num->A->bool) D m`;
    `\f:A. lh_two_target (k:num->A->bool) D m`] LH_BIND_LAWS) THEN
  ASM_SIMP_TAC[LH_TWO_ANSWER_LAWS; LH_IMAX; NOT_SUC; ARITH_RULE `MAX n n = n`]);;

let LH_TWO_PEER_LAWS = prove
 (`!k:num->A->bool D. oc_sizes k /\ lh_two_fibres k D
    ==> lh_two_peer_type k D IN lh_class k (SUC(SUC 0)) /\
        lh_two_peer k D IN lh_el k (lh_two_peer_type k D) /\
        (!m. m IN lh_el k (lh_two_mot k D) ==>
             lh_app k (lh_two_peer k D) m = lh_two_after_value k D m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_TWO_PEER_TYPE; LH_TWO_PEER] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`SUC(SUC 0)`;`SUC 0`;
    `lh_two_mot (k:num->A->bool) D`;`lh_two_after (k:num->A->bool) D`] LH_BIND_LAWS) THEN
  ASM_SIMP_TAC[LH_TWO_MOT_LAWS; LH_TWO_AFTER_LAWS; LH_IMAX; NOT_SUC;
               ARITH_RULE `MAX (SUC(SUC 0)) (SUC 0) = SUC(SUC 0)`]);;

let LH_TWO_REDUCE = prove
 (`!k:num->A->bool D m f a b z.
    oc_sizes k /\ lh_two_fibres k D /\
    m IN lh_el k (lh_two_mot k D) /\ f IN lh_el k (lh_two_branch k D m) /\
    a IN lh_class k 0 /\ b IN lh_class k 0 /\ z IN lh_el k (lh_run_args k D [a;b])
    ==> lh_run_args k (lh_two_peer k D) [m;f;a;b;z] = lh_run_args k f [a;b] /\
        lh_run_args k f [a;b] IN lh_el k (lh_run_args k m [a;b;z])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_TWO_NODE_LAWS) THEN
  SUBGOAL_THEN `z = lh_two_node (k:num->A->bool) D a b` SUBST1_TAC THENL
   [UNDISCH_TAC `z IN lh_el (k:num->A->bool) (lh_run_args k D [a;b])` THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [LH_RUN_ARGS] THEN
    GEN_REWRITE_TAC LAND_CONV [LH_RUN_ARGS] THEN
    ASM_SIMP_TAC[LH_TWO_PEER_LAWS; LH_TWO_AFTER_LAWS; LH_TWO_ANSWER_LAWS];
    MP_TAC(ISPECL [`k:num->A->bool`;`SUC 0`;
      `\a b:A. lh_run_args k m [a;b;lh_two_node k D a b]`] LH_TWO_BIND) THEN
    ASM_SIMP_TAC[LT_0; LH_TWO_MOT_LAWS; GSYM LH_TWO_BRANCH]]);;
