(* Use the same selected base tuple and ceiling inside the continuation.
   Only global names 1 and 2 at [] and projections of 0 are added. *)
let LH_TWO_NEXT = new_definition
 `lh_two_next (k:num->A->bool) e (w:lh_symbol->A list->A) a z xs =
    let D = lh_two_roots k (lh_select_levels e a []) (lh_select_cap e a)
              (lh_global 0 []) [] in
    if z = lh_global 1 [] /\ xs = [] then lh_two_ctor k D
    else if z = lh_global 2 [] /\ xs = [] then lh_two_peer k D
    else if (?i. z = lh_projection 0 i) /\ LENGTH xs = 1 then
      lh_select_field k (@i. z = lh_projection 0 i) (HD xs)
    else w z xs`;;

let LH_TWO_TABLE = new_definition
 `lh_two_table (k:num->A->bool) raw r =
    lh_advance k raw (lh_with_roots k (lh_two_next k)) [] (lh_initial k)
      (lh_two_record r)`;;

let LH_TWO_VALUES = new_definition
 `lh_two_values (k:num->A->bool) D w <=>
    w (lh_global 0 []) [] = D /\
    w (lh_global 1 []) [] = lh_two_ctor k D /\
    w (lh_global 2 []) [] = lh_two_peer k D /\
    (!i z. w (lh_projection 0 i) [z] = lh_select_field k i z)`;;

let LH_TWO_VALUES_AT = prove
 (`!k:num->A->bool raw r.
    lh_two_values k (lh_two_root k r) (lh_two_table k raw r)`,
  REWRITE_TAC[LH_TWO_VALUES; LH_TWO_TABLE; LH_TWO_ADVANCE_ROOT] THEN
  REWRITE_TAC[LH_ADVANCE; LH_WITH_ROOTS; LH_ROOT_ENTRY; LH_TWO_RECORD;
    FST; LH_TWO_TX; LH_DECIDE; injectivity "lh_tx"; LH_TWO_ROOT;
    LET_DEF; LET_END_DEF; LH_TWO_NEXT; LH_SYMBOL_INJ; distinctness "lh_symbol";
    LENGTH; HD; NOT_CONS_NIL; ARITH] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  REWRITE_TAC ([MAP; MEM; ARITH; SELECT_REFL] @ lh_two_header_rules) THEN
  REWRITE_TAC[LH_TWO_NEXT; LET_DEF; LET_END_DEF; LH_SYMBOL_INJ; ARITH;
    MESON[SELECT_REFL] `!x:num. (@y. x = y) = x`]);;

let LH_TWO_MOTIVE = new_definition
 `lh_two_motive = lh_lam_tm (lh_sort_tm lh_zero)
      (lh_lam_tm (lh_sort_tm lh_zero)
        (lh_lam_tm (lh_call 0 [] [lh_var 1;lh_var 0]) (lh_sort_tm lh_zero)))`;;

let LH_TWO_EXAMPLE_INPUTS = prove
 (`!k:num->A->bool D w r d.
    let E = lh_eval k w r d in
    oc_sizes k /\ lh_two_fibres k D /\ lh_two_values k D w
    ==> E lh_two_motive IN lh_el k (lh_two_mot k D) /\
        E lh_two_method IN lh_el k (lh_two_branch k D (E lh_two_motive)) /\
        (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
               lh_run_args k (E lh_two_method) [a;b] = b)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_TWO_VALUES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `lh_eval (k:num->A->bool) w r d lh_two_motive = lh_two_abs k D (\a b z. lh_sort k 0) /\
    lh_eval k w r d lh_two_method = lh_two_lam k (\a b. b)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[LH_TWO_MOTIVE; LH_TWO_METHOD; LH_EVAL; LH_CALL; LH_APPS;
      LH_PUSH; ARITH_RULE `1 = SUC 0`; MAP; LH_LEVAL; LH_TWO_ABS; LH_TWO_LAM;
      LH_RUN_ARGS]; ALL_TAC] THEN
  REWRITE_TAC[LH_TWO_BRANCH] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`SUC 0`;
    `\a b:A. lh_run_args k (lh_two_abs k D (\x y z. lh_sort k 0))
      [a;b;lh_two_node k D a b]`] LH_TWO_BIND) THEN
  ASM_SIMP_TAC[LH_TWO_MOT_LAWS; LH_SORT_CLASS; LH_EL_POINTS; LT_0]);;

let LH_TWO_EVALUATE = prove
 (`!k:num->A->bool raw s r d a b.
    let w = lh_two_table k raw s in
    let E = lh_eval k w r d and D = w (lh_global 0 []) [] in
    let z = lh_run_args k (w (lh_global 1 []) []) [a;b] in
    oc_sizes k /\ a IN lh_class k 0 /\ b IN lh_class k 0 ==>
      E lh_two_motive IN lh_el k (lh_two_mot k D) /\
      E lh_two_method IN lh_el k (lh_two_branch k D (E lh_two_motive)) /\
      z = lh_make k (SUC 0) (lh_run_args k D [a;b]) 0 [a;b] /\
      z IN lh_el k (lh_run_args k D [a;b]) /\
      w (lh_projection 0 0) [z] = a /\ w (lh_projection 0 1) [z] = b /\
      lh_run_args k (w (lh_global 2 []) []) [E lh_two_motive;E lh_two_method;a;b;z] = b`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_two_root (k:num->A->bool) s`;
    `lh_two_table (k:num->A->bool) raw s`;`r:num->num`;`d:num->A`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_EXAMPLE_INPUTS)) THEN
  ASM_SIMP_TAC[LH_TWO_ROOT_FIBRES; LH_TWO_VALUES_AT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`s:num->num`]
    (REWRITE_RULE[LH_TWO_VALUES] LH_TWO_VALUES_AT)) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`;`lh_two_root (k:num->A->bool) s`]
    LH_TWO_NODE_LAWS) THEN ASM_SIMP_TAC[LH_TWO_ROOT_FIBRES] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[LH_TWO_ROOT_FIBRES; LH_TWO_CTOR_LAWS; LH_TWO_REDUCE;
               GSYM LH_TWO_NODE]);;
