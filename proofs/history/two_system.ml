(* The compact rules use the two written given fields, the written
   result indices and the node read from the restored carrier. *)
let LH_TWO_ROWS = new_definition
 `lh_two_rows (j:num) = [lh_given (lh_sort_tm lh_zero);lh_given (lh_sort_tm lh_zero)]`;;

let LH_TWO_OUTPUT = new_definition
 `lh_two_output (k:num->A->bool) D shape (g:A->A) =
    let ys = lh_untuple k (SND (lh_unpair k shape)) in
    lh_two_node k D (HD ys) (HD (TL ys))`;;

let LH_TWO_SYSTEM = new_definition
 `lh_two_system (k:num->A->bool) w r d D =
    lh_compact_rules k (lh_eval k w r) d {0} lh_two_rows (\j. 0)
      (\j. [lh_var 1;lh_var 0]) (lh_two_output k D)`;;

let LH_TWO_SHAPE = new_definition
 `lh_two_shape (k:num->A->bool) a b = lh_pair k (lh_nat k 0) (lh_tuple k [a;b])`;;

let LH_TWO_APPLICABLE = prove
 (`!k:num->A->bool w r d D s g.
    oc_sizes k ==>
    (lh_applicable (lh_two_system k w r d D) (s,g) <=>
      ?a b. a IN lh_class k 0 /\ b IN lh_class k 0 /\ s = lh_two_shape k a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LH_TWO_SYSTEM; LH_COMPACT_APPLICABLE; LH_SHAPE_PORTS; LH_PORTS;
    LH_TWO_ROWS; LH_SLOT_CASE; NOT_IN_EMPTY; LH_SHAPE_SET; IN_ELIM_THM;
    LH_CHOICES; LH_EVAL; LH_LEVAL; LH_EL_POINTS; IN_SING; LH_IN_SIGMA;
    LH_TWO_SHAPE; CONJUNCT2 LH_TUPLE] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM; GSYM CONJ_ASSOC] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN REFL_TAC);;

let LH_TWO_SHAPE_LAWS = prove
 (`!k:num->A->bool w r d D a b g.
    let S = lh_two_system k w r d D and s = lh_two_shape k a b in
    oc_sizes k /\ a IN lh_class k 0 /\ b IN lh_class k 0
    ==> lh_applicable S (s,g) /\ lh_row_number k s = 0 /\
        lh_out S (s,g) = ((0,[a;b]),lh_two_node k D a b) /\
        lh_stored k (lh_eval k w r) d lh_two_rows s g F = [a;b] /\
        (!u. lh_stored k (lh_eval k w r) d lh_two_rows s u T = [])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LH_TWO_APPLICABLE] THEN MAP_EVERY EXISTS_TAC [`a:A`;`b:A`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) a /\ lh_valid k b` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_TYPE_VALID]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_TWO_SYSTEM; LH_COMPACT_RULES; LH_SHAPE_RULES; LH_OUT;
    LH_SHAPE_INDEX; LH_TWO_OUTPUT; LH_INDEX_AT; LH_EXTEND_TUPLE; LH_TWO_SHAPE;
    FST; SND; LET_DEF; LET_END_DEF; LH_NUMBERED_PAIR; LH_TUPLE_VALID; ALL;
    LH_UNTUPLE_TUPLE; MAP; REVERSE; ITLIST; APPEND; LH_EVAL; LH_PUSH; HD; TL;
    ARITH_RULE `1 = SUC 0`; LH_STORED; LH_TWO_ROWS; LH_ASSEMBLE; LH_SLOT_CASE] THEN
  ASM_SIMP_TAC[CONJUNCT2 LH_TUPLE; LH_UNPAIR_PAIR; LH_TUPLE_VALID; LH_PAIR_VALID; ALL]);;

let LH_TWO_ACTION = new_definition
 `lh_two_action (k:num->A->bool) w r d f =
    lh_run_method k (lh_eval k w r) d lh_two_rows (\j. f)`;;

let LH_TWO_PRED = new_definition
 `lh_two_pred (k:num->A->bool) m (q:(num#A list)#A) =
    lh_el k (lh_run_args k m (APPEND (SND (FST q)) [SND q]))`;;

let LH_TWO_ACTION_AT = prove
 (`!k:num->A->bool w r d D f c.
    let S = lh_two_system k w r d D in
    oc_sizes k /\ lh_applicable S c ==>
      ?a b. a IN lh_class k 0 /\ b IN lh_class k 0 /\
            lh_out S c = ((0,[a;b]),lh_two_node k D a b) /\
            (!u. lh_two_action k w r d f c u = lh_run_args k f [a;b])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[LH_TWO_APPLICABLE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`a:A`;`b:A`] THEN
  ASM_SIMP_TAC[LH_TWO_ACTION; LH_RUN_METHOD; FST; SND; APPEND_NIL;
    REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_SHAPE_LAWS]);;

let LH_TWO_METHODS = prove
 (`!k:num->A->bool w r d D m f.
    let S = lh_two_system k w r d D and act = lh_two_action k w r d f in
    oc_sizes k /\ lh_two_fibres k D /\
    m IN lh_el k (lh_two_mot k D) /\ f IN lh_el k (lh_two_branch k D m)
    ==> lh_methods S (lh_two_pred k m) act /\ lh_compatible S (lh_two_pred k m) act`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let desc = REWRITE_RULE[LET_DEF; LET_END_DEF]
    (ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
      `D:A`;`f:A`] LH_TWO_ACTION_AT) in
  let read = FIRST_X_ASSUM(fun th -> STRIP_ASSUME_TAC
    (MATCH_MP desc (CONJ (ASSUME `oc_sizes (k:num->A->bool)`) th))) in
  REWRITE_TAC[LH_METHODS; LH_COMPATIBLE] THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN read THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_TWO_NODE_LAWS) THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`D:A`;`m:A`;`f:A`;`a':A`;`b:A`;
      `lh_two_node (k:num->A->bool) D a' b`] LH_TWO_REDUCE) THEN
    ASM_SIMP_TAC[LH_TWO_PRED; FST; SND; APPEND];
    ASM_REWRITE_TAC[];
    read THEN UNDISCH_TAC `lh_out (lh_two_system (k:num->A->bool) w r d D) w' =
      lh_out (lh_two_system k w r d D) u` THEN
    ASM_REWRITE_TAC[PAIR_EQ; CONS_11] THEN MESON_TAC[]]);;

let LH_TWO_SOLUTION = prove
 (`!k:num->A->bool w r d D m f a b z.
    let S = lh_two_system k w r d D and act = lh_two_action k w r d f in
    oc_sizes k /\ lh_two_fibres k D /\
    m IN lh_el k (lh_two_mot k D) /\ f IN lh_el k (lh_two_branch k D m) /\
    a IN lh_class k 0 /\ b IN lh_class k 0 /\ z IN lh_el k (lh_run_args k D [a;b])
    ==> lh_run_args k (lh_two_peer k D) [m;f;a;b;z] =
         lh_answer S (lh_two_pred k m) act ((0,[a;b]),z)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_TWO_NODE_LAWS) THEN
  UNDISCH_TAC `z IN lh_el (k:num->A->bool) (lh_run_args k D [a;b])` THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`lh_two_system (k:num->A->bool) w r d D`;
    `lh_two_pred (k:num->A->bool) m`;`lh_two_action (k:num->A->bool) w r d f`;
    `lh_two_shape (k:num->A->bool) a b,I:A->A`] LH_ANSWER_ROW) THEN
  let shape = REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_SHAPE_LAWS in
  ASM_SIMP_TAC[shape; LH_TWO_REDUCE; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_METHODS] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[shape; LH_TWO_ACTION; LH_RUN_METHOD; FST; SND; APPEND_NIL]);;
