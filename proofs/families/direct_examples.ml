(* Two indexed families, one base row and calls in both directions.
   The child indices are explicit and the two peers are distinct slots. *)
let LH_DIRECT_PAIR = new_definition
 `lh_direct_pair f g a b c t =
    let ix = [lh_assume t] in
    let u = lh_fam f [] ix (lh_succ lh_zero)
      [lh_con a [] [] [lh_numeral 0];
       lh_con b [] [lh_assume (lh_call g [] [lh_numeral 1])] [lh_numeral 2]]
    and v = lh_fam g [] ix (lh_succ lh_zero)
      [lh_con c [] [lh_assume (lh_call f [] [lh_numeral 0])] [lh_numeral 1]] in
    [lh_component u [] [] u [[];[lh_child 1 [] [lh_numeral 1]]];
     lh_component v [] [] v [[lh_child 0 [] [lh_numeral 0]]]]`;;

(* An old one-field structure at a parameter whose expansion is a child. *)
let LH_SPECIAL_PAIR = new_definition
 `lh_special_pair f c t =
    let u = lh_fam f [lh_assume (lh_sort_tm (lh_succ lh_zero))] [] (lh_succ lh_zero)
               [lh_con c [] [lh_assume (lh_var 0)] []]
    and v = lh_fam f [] [] (lh_succ lh_zero) [lh_con c [] [lh_assume t] []] in
    lh_component u [] [t] v [[lh_child 0 [] []]]`;;

let lh_direct_row_tac =
  REWRITE_TAC[LH_ROW_BODY; LH_DIRECT_PAIR; LH_SPECIAL_PAIR; LH_RENAME; LH_ROW_SHAPES; LH_ROWS; LH_CONCAT_MAP;
    LH_SPEC; LH_SHAPES; LH_CTORS; LH_ENUM; LH_CHILDREN; LH_SELECT_METHOD;
    LH_AT_POS; LH_RECUR_CALL; LH_ANSWER_BODY; LH_CHILD_BODY; LH_INPUTS; LH_CHILD_ARGS; LH_TARGET;
    LH_WIDTH; LH_PCOUNT; LH_FIXED_ARGS; LH_ABSTRACT; LH_VARS; LH_APPS; LH_CALL;
    LH_TREN; LH_TSUB; LET_DEF; LET_END_DEF; ITLIST; I_THM; LENGTH; list_of_seq;
    EL; HD; TL; MAP; REVERSE; FILTER; APPEND; FST; SND; distinctness "lh_shape";
    ONE; ARITH_RULE `2 = SUC (SUC 0)`; ARITH_RULE `3 = SUC (SUC (SUC 0))`; ADD_CLAUSES; SUB_SUC; SUB_0; PRE] THEN CONV_TAC NUM_REDUCE_CONV;;

let LH_PAIR_SOURCE_ROWS = prove
 (`!f g a b c t r s.
    let vs = lh_direct_pair f g a b c t in
    lh_rows vs = [(0,0);(0,1);(1,0)] /\
    lh_row_body [] vs [r;s] 1 =
      lh_apps (lh_var 2) [lh_var 0;lh_call s []
       [lh_var 5;lh_var 4;lh_var 3;lh_var 2;lh_var 1;lh_numeral 1;lh_var 0]] /\
    lh_row_body [] vs [r;s] 2 =
      lh_apps (lh_var 1) [lh_var 0;lh_call r []
       [lh_var 5;lh_var 4;lh_var 3;lh_var 2;lh_var 1;lh_numeral 0;lh_var 0]]`,
  REPEAT GEN_TAC THEN lh_direct_row_tac);;

let LH_SPECIAL_SOURCE_ROW = prove
 (`!f c t peer.
    lh_row_body [] [lh_special_pair f c t] [peer] 0 =
      lh_apps (lh_var 1) [lh_var 0;lh_call peer []
        [lh_var 3;lh_var 2;lh_var 1;lh_var 0]]`,
  REPEAT GEN_TAC THEN lh_direct_row_tac);;

let LH_SPECIAL_MAJOR = prove
 (`!f c t e m r cap p g us qs xs z z' carrier.
    let a = lh_special_pair f c t in
    lh_major_mode e m r cap p g [a] a (lh_row_ctor [a] 0) (lh_row_shapes [a] 0)
      us qs xs z z' carrier <=> z = z'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_MAJOR_MODE; LH_K_GUARD; LH_FIELDS; LH_ROW_CTOR;
     ALL; NOT_CONS_NIL; LH_OWNER; LH_LEQUIV; LH_LEVAL] THEN lh_direct_row_tac THEN
  REWRITE_TAC[LH_FIELDS; ALL; NOT_CONS_NIL; distinctness "lh_shape"]);;

let LH_TOKEN_SHAPE = new_definition
 `lh_token_shape f c a t =
    lh_fam f [] [lh_assume a] lh_zero [lh_con c [] [lh_assume a] [t]]`;;

let LH_TOKEN_INDEX = prove
 (`!e m r cap f c a.
     lh_large_elim e m r cap [lh_token_shape f c a (lh_var 0)] lh_zero`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_LARGE_ELIM] THEN DISJ2_TAC THEN
  EXISTS_TAC `lh_token_shape f c a (lh_var 0)` THEN REWRITE_TAC[LH_TOKEN_SHAPE; LH_CTORS] THEN
  DISJ2_TAC THEN EXISTS_TAC `lh_con c [] [lh_assume a] [lh_var 0]` THEN
  REWRITE_TAC[LH_SINGLETON_FIELDS; LH_PARS; LH_FIELDS; LH_RESULTS; MEM; LENGTH] THEN
  EXISTS_TAC `a:lh_term` THEN REWRITE_TAC[]);;

let LH_HIDDEN_INDEX = prove
 (`!e m r cap f c a succ.
     lh_large_elim e m r cap
       [lh_token_shape f c a (lh_apply (lh_const_tm succ []) (lh_var 0))] lh_zero
     <=> lh_proof_field e m r cap [] a`,
  REWRITE_TAC[LH_LARGE_ELIM; LH_TOKEN_SHAPE; LH_LEVAL; LT_REFL; CONS_11;
    UNWIND_THM2; UNWIND_THM1; LH_CTORS; LH_SINGLETON_FIELDS; LH_PARS; LH_FIELDS;
    LH_RESULTS; MEM; LENGTH; NOT_CONS_NIL; LH_TERM_DISTINCT; LH_ENTRY_INJ] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN REWRITE_TAC[LH_CTORS; LH_SINGLETON_FIELDS;
    LH_PARS; LH_FIELDS; LH_RESULTS; MEM; LENGTH; LH_TERM_DISTINCT; LH_ENTRY_INJ]);;

let LH_EMPTY_SOURCE = prove
 (`!e m r cap f ix.
     lh_large_elim e m r cap [lh_fam f [] ix lh_zero []] lh_zero`,
  REWRITE_TAC[LH_LARGE_ELIM] THEN REPEAT GEN_TAC THEN DISJ2_TAC THEN
  EXISTS_TAC `lh_fam f [] ix lh_zero []` THEN REWRITE_TAC[LH_CTORS]);;

let LH_EMPTY_DIRECT = prove
 (`!k:num->A->bool h v d b tab rows owner result tag desc q.
    lh_direct_ready k h v d b tab ({}:num->bool) rows /\ desc q IN lh_stage k h
    ==> lh_el k (lh_direct_header k h v d b tab {} rows owner result tag desc q) = {}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_DIRECT_REALIZE] THEN
  REWRITE_TAC[EXTENSION; LH_DIRECT_CASES; LH_DIRECT_RULES; LH_COMPACT_APPLICABLE;
              LH_SHAPE_SET; IN_ELIM_THM; NOT_IN_EMPTY]);;

let LH_DEPENDENT_RECORD = prove
 (`!k:num->A->bool w r d f us l.
    oc_sizes k /\ lh_valid k l ==>
    let t = lh_pi_tm (lh_sort_tm lh_zero) (lh_pi_tm (lh_var 0) (lh_call f us [])) in
    let z = lh_node k l [lh_top k;lh_star k] in
    lh_telescope_values k w r d t [lh_top k;lh_star k] /\
    lh_select_field k 0 z = lh_top k /\ lh_select_field k 1 z = lh_star k /\
    lh_select_field k 1 z IN lh_el k (lh_select_field k 0 z) /\
    z = lh_node k l [lh_select_field k 0 z;lh_select_field k 1 z]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) (lh_top k) /\ lh_valid k (lh_star k)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_BASIC_STAGE; LH_STAGE_VALID; LT_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[LET_DEF; LET_END_DEF; LH_PROJECT_NODE; ALL; ONE; EL; TL; HD;
    LH_EL_POINTS; IN_SING; LH_TELESCOPE_VALUES; LH_TERM_INJ; UNWIND_THM1; UNWIND_THM2;
    LH_EVAL; LH_PUSH; LH_LEVAL; LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT] THEN
  MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`;`lh_pi_tm (lh_var 0) (lh_call f us [])`] THEN
  ASM_SIMP_TAC[LH_EVAL; LH_LEVAL; LH_EL_POINTS; LH_TRUTHS; LH_CLASS_ZERO; IN_INSERT] THEN
  MAP_EVERY EXISTS_TAC [`lh_var 0`;`lh_call f us []`] THEN
  ASM_SIMP_TAC[LH_EVAL; LH_PUSH; LH_EL_POINTS; IN_SING] THEN MESON_TAC[]);;

let LH_DEPENDENT_TRAVERSE = prove
 (`!e m r cap p g f x h a.
    p (lh_field g f x h 0 (lh_pi_tm a (lh_var 0))) /\
    lh_legal r cap p g f x h 0 a /\ lh_has p g (lh_proj_tm f 0 x) a
    ==> lh_traverse e m r cap p g f x h 1 (lh_proj_tm f 0 x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_TRAVERSE; ONE] THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`0`;`a:lh_term`;`lh_var 0`] THEN
  ASM_REWRITE_TAC[LH_PLUG; LH_SUB; LH_PUSH]);;

let LH_SIMPLE_INTRO = prove
 (`!k:num->A->bool v d cs rows owner result n j f.
    oc_sizes k /\ j IN cs /\ lh_tuple k [] IN lh_choices k v d (rows j) /\
    (!x. x IN lh_ports k v d (rows j) 0 (lh_tuple k []) ==>
     f x IN lh_fiber (lh_compact_rules k v d cs rows owner result n)
                      (lh_port_target k v d (rows j) 0 (lh_tuple k []) x))
    ==> n (lh_pair k (lh_nat k j) (lh_tuple k [])) f IN
        lh_fiber (lh_compact_rules k v d cs rows owner result n)
                 (lh_index_at v d (owner j) (result j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_REWRITE_TAC I [LH_COMPACT_CASES] THEN
  MAP_EVERY EXISTS_TAC [`lh_pair (k:num->A->bool) (lh_nat k j) (lh_tuple k [])`;`f:A->A`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LH_SHAPE_SET; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`j:num`;`lh_tuple (k:num->A->bool) []`] THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[LH_SHAPE_PORTS; LH_SHAPE_TARGET; LH_SHAPE_INDEX; LET_DEF; LET_END_DEF;
      LH_NUMBERED_PAIR; LH_TUPLE_VALID; ALL; LH_EXTEND_TUPLE; LH_UNTUPLE_TUPLE;
      REVERSE; ITLIST]]);;

let LH_SIMPLE_CHILD = prove
 (`!k:num->A->bool v d cs rows owner result n j i ts z.
    oc_sizes k /\ j IN cs /\ rows j = [lh_branch i [] ts] /\
    z IN lh_fiber (lh_compact_rules k v d cs rows owner result n) (lh_index_at v d i ts)
    ==> n (lh_pair k (lh_nat k j) (lh_tuple k [])) (\x. z) IN
        lh_fiber (lh_compact_rules k v d cs rows owner result n)
                 (lh_index_at v d (owner j) (result j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_SIMPLE_INTRO THEN
  ASM_REWRITE_TAC[LH_CHOICES; LH_SLOT_CASE; IN_SING; LH_DIRECT_PORT] THEN
  GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LH_PORT_TARGET; LH_SLOT_CASE; LH_NUMBERED_PAIR; LH_TUPLE_VALID; ALL;
    LH_EXTEND_TUPLE; LH_UNTUPLE_TUPLE; REVERSE; ITLIST]);;

let LH_PAIR_GENERATES = prove
 (`!k:num->A->bool v d rows owner result n.
    oc_sizes k /\ rows 0 = [] /\ rows 1 = [lh_branch 1 [] [lh_numeral 1]] /\
    rows 2 = [lh_branch 0 [] [lh_numeral 0]] /\
    owner 0 = 0 /\ owner 1 = 0 /\ owner 2 = 1 /\
    result 0 = [lh_numeral 0] /\ result 1 = [lh_numeral 2] /\ result 2 = [lh_numeral 1]
    ==> let sys = lh_compact_rules k v d {0,1,2} rows owner result n in
        let shape = \j. lh_pair k (lh_nat k j) (lh_tuple k []) in
        let a = n (shape 0) (\x. lh_star k) in
        let b = n (shape 2) (\x. a) in
        let c = n (shape 1) (\x. b) in
        a IN lh_fiber sys (0,[v d (lh_numeral 0)]) /\
        b IN lh_fiber sys (1,[v d (lh_numeral 1)]) /\
        c IN lh_fiber sys (0,[v d (lh_numeral 2)])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;`{0,1,2}`;
    `rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;`n:A->(A->A)->A`] in
  MP_TAC(ISPECL (args @ [`0`;`\x:A. lh_star k:A`]) LH_SIMPLE_INTRO) THEN
  ASM_REWRITE_TAC[LH_CHOICES; LH_PORTS; NOT_IN_EMPTY; IN_SING; IN_INSERT; LH_INDEX_AT; MAP] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL (args @ [`2`;`0`;`[lh_numeral 0]`;
    `(n:A->(A->A)->A) (lh_pair k (lh_nat k 0) (lh_tuple k [])) (\x. lh_star k)`]) LH_SIMPLE_CHILD) THEN
  ASM_REWRITE_TAC[IN_INSERT; LH_INDEX_AT; MAP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (args @ [`1`;`1`;`[lh_numeral 1]`;
    `(n:A->(A->A)->A) (lh_pair k (lh_nat k 2) (lh_tuple k []))
      (\x. n (lh_pair k (lh_nat k 0) (lh_tuple k [])) (\x. lh_star k))`]) LH_SIMPLE_CHILD) THEN
  ASM_REWRITE_TAC[IN_INSERT; LH_INDEX_AT; MAP]);;

let LH_PAIR_SLOTS = new_definition
 `lh_pair_slots j =
   if j = 0 then [] else
   if j = 1 then [lh_branch 1 [] [lh_numeral 1]]
   else [lh_branch 0 [] [lh_numeral 0]]`;;

let LH_PAIR_DIRECT = prove
 (`!k:num->A->bool h v d b tab f g x y z t.
   oc_sizes k ==>
   let vs = lh_direct_pair f g x y z t in
   let owner = \j. FST (EL j (lh_rows vs)) in
   let tag = \j. SND (EL j (lh_rows vs)) in
   let result = \j. lh_results (lh_row_ctor vs j) in
   let sys = lh_direct_rules k h v d b tab {0,1,2} lh_pair_slots owner result tag in
   ?a c e. a IN lh_fiber sys (0,[v d (lh_numeral 0)]) /\
           c IN lh_fiber sys (1,[v d (lh_numeral 1)]) /\
           e IN lh_fiber sys (0,[v d (lh_numeral 2)])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_DIRECT_RULES] THEN
  ABBREV_TAC `vs = lh_direct_pair f g x y z t` THEN
  ABBREV_TAC `owner = \j. FST (EL j (lh_rows vs))` THEN
  ABBREV_TAC `tag = \j. SND (EL j (lh_rows vs))` THEN
  ABBREV_TAC `result = \j. lh_results (lh_row_ctor vs j)` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;
    `lh_pair_slots`;`owner:num->num`;`result:num->lh_term list`;
    `lh_direct_node (k:num->A->bool) h v d b tab lh_pair_slots owner result tag`]
    LH_PAIR_GENERATES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["owner";"result";"vs"] THEN
    REWRITE_TAC[LH_PAIR_SLOTS; LH_ROW_CTOR; LH_RESULTS; ARITH] THEN
    lh_direct_row_tac THEN REWRITE_TAC[LH_RESULTS];
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[]]);;

let LH_DIRECT_ONE_FIELD = prove
 (`!k:num->A->bool v d i ts x f.
   lh_assemble k v d [lh_branch i [] ts] 0 x f F =
     [f (lh_pair k (lh_nat k 0) (lh_tuple k []))] /\
   lh_assemble k v d [lh_branch i [] ts] 0 x f T =
     [f (lh_pair k (lh_nat k 0) (lh_tuple k []))]`,
  REWRITE_TAC[LH_ASSEMBLE; LH_SLOT_CASE; LH_CURRY_INPUTS; o_THM]);;

let LH_SPECIAL_COMPUTES = prove
 (`!k:num->A->bool v d rows owner result n p m s f j i ts.
    let sys = lh_compact_rules k v d {j} rows owner result n in
    let act = lh_run_method k v d rows m in
    let ans = lh_answer sys p act in
    let port = lh_pair k (lh_nat k 0) (lh_tuple k []) in
    lh_methods sys p act /\ lh_compatible sys p act /\ lh_applicable sys (s,f) /\
    lh_row_number k s = j /\ rows j = [lh_branch i [] ts]
    ==> ans (lh_out sys (s,f)) =
        lh_app k (lh_app k (m j) (f port)) (ans (lh_input_at sys (s,f) port))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`lh_compact_rules (k:num->A->bool) v d {j} rows owner result n`;
    `p:(num#A list)#A->A->bool`;`lh_run_method (k:num->A->bool) v d rows m`;
    `(s:A,f:A->A)`] LH_ANSWER_ROW) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [LH_RUN_METHOD] THEN
  ASM_REWRITE_TAC[LH_STORED; LH_DIRECT_ONE_FIELD; APPEND; LH_RUN_ARGS; o_THM]);;
