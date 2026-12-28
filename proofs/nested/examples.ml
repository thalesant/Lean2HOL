(* Two spellings, one value. The alias is an interpreted identity. *)
let LH_ALIAS_ARGUMENT = prove
 (`!k:num->A->bool w r d a x i.
    oc_sizes k /\ lh_eval k w r d a IN lh_class k i /\
    lh_eval k w r d x IN lh_el k (lh_eval k w r d a)
    ==> lh_eval k w r d (lh_apply (lh_lam_tm a (lh_var 0)) x) = lh_eval k w r d x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_EVAL; LH_PUSH] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`i:num`;`lh_eval (k:num->A->bool) w r d a`;
    `\y:A. lh_eval (k:num->A->bool) w r d a`;`\y:A. y`] LH_BETA) THEN
  ASM_REWRITE_TAC[LH_TYPED; LH_SECTION] THEN ASM_MESON_TAC[]);;

let LH_TWO_KEYS = prove
 (`!fs us a x.
    let q = lh_nested fs us [x] in
    let r = lh_nested fs us [lh_apply (lh_lam_tm a (lh_var 0)) x] in
    ~(q = r) /\ lh_firsts [q;r;q] = [q;r]`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_FIRSTS; ITLIST; FILTER; CONS_11;
    injectivity "lh_instance"] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `~(x = lh_apply (lh_lam_tm a (lh_var 0)) x)` ASSUME_TAC THENL
   [SPEC_TAC(`x:lh_term`,`x:lh_term`) THEN MATCH_MP_TAC LH_TERM_INDUCT THEN
    REWRITE_TAC[LH_TERM_INJ; distinctness "lh_term"] THEN MESON_TAC[];
    SUBGOAL_THEN `~(lh_apply (lh_lam_tm a (lh_var 0)) x = x)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[FILTER; CONS_11; injectivity "lh_instance"]]]);;

(* The carrier here is the very same HOL list in each of the three
   positions. Index 2 is pair, 0 and 1 are Q and R. The tail is an
   active input of each cons. Its answer is ignored by these methods. *)
let LH_SHARED_RULES = new_definition
 `lh_shared_rules :(num,num,A list,num#A list)lh_system =
    lh_rules (\w. T) (\w. w)
      (\w. if FST w = 2 then {0,1,2} else if SND w = [] then {} else {0})
      (\w p. if FST w = 2 then ((if p = 1 then 1 else 0),SND w)
             else (FST w,TL (SND w)))`;;

let LH_SHARED_METHOD = new_definition
 `lh_shared_method (w:num#A list) (a:num->num) =
    if FST w = 2 then 100 * a 0 + 10 * a 1 + a 2
    else if FST w = 0 then (if SND w = [] then 1 else 3)
    else if SND w = [] then 2 else 4`;;

let LH_SHARED_GENERATED = prove
 (`!xs:A list i. ~(i = 2) ==> (i,xs) IN lh_generated lh_shared_rules`,
  LIST_INDUCT_TAC THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [LH_GENERATED_CASES] THENL
   [EXISTS_TAC `(i:num,[]:A list)`; EXISTS_TAC `(i:num,CONS (h:A) t)`] THEN
  ASM_REWRITE_TAC[LH_APPLICABLE; LH_SHARED_RULES; LH_OUT; LH_ENABLED; LH_POSITIONS;
    LH_INPUT_AT; NOT_IN_EMPTY; NOT_CONS_NIL; IN_SING; TL] THEN REWRITE_TAC[GSYM LH_SHARED_RULES] THEN ASM_SIMP_TAC[]);;

let LH_SHARED_APPLICABLE = prove
 (`!xs:A list i. lh_applicable lh_shared_rules (i,xs)`,
  REWRITE_TAC[LH_APPLICABLE; LH_SHARED_RULES; LH_ENABLED; LH_POSITIONS; LH_INPUT_AT] THEN
  REWRITE_TAC[GSYM LH_SHARED_RULES] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC LH_SHARED_GENERATED THEN
  ASM_REWRITE_TAC[] THEN TRY COND_CASES_TAC THEN ARITH_TAC);;

let LH_SHARED_COMPUTE = prove
 (`!i xs:A list.
    lh_answer lh_shared_rules (\w. (:num)) lh_shared_method (i,xs) =
    lh_shared_method (i,xs)
      (\p. lh_answer lh_shared_rules (\w. (:num)) lh_shared_method
       (if i = 2 then ((if p = 1 then 1 else 0),xs) else (i,TL xs)))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `lh_methods (lh_shared_rules:(num,num,A list,num#A list)lh_system)
                (\w. (:num)) lh_shared_method` ASSUME_TAC THENL
   [REWRITE_TAC[LH_METHODS; IN_UNIV; LH_SHARED_RULES; LH_POSITIONS; LH_SHARED_METHOD] THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`lh_shared_rules:(num,num,A list,num#A list)lh_system`;
    `\w:num#A list. (:num)`;`lh_shared_method:num#A list->(num->num)->num`;
    `(i:num,xs:A list)`] LH_ANSWER_ROW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_SHARED_APPLICABLE] THEN MATCH_MP_TAC LH_INJECTIVE_COMPATIBLE THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[LH_SHARED_RULES; LH_OUT] THEN MESON_TAC[];
    REWRITE_TAC[LH_SHARED_RULES; LH_OUT; LH_INPUT_AT; o_DEF]]);;

let LH_SHARED_ANSWERS = prove
 (`(!xs:A list. lh_answer lh_shared_rules (\w. (:num)) lh_shared_method (2,xs) =
        (if xs = [] then 121 else 343))`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [LH_SHARED_COMPUTE] THEN
  REWRITE_TAC[LH_SHARED_METHOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[LH_SHARED_COMPUTE] THEN REWRITE_TAC[LH_SHARED_METHOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let LH_NESTED_BLOCKED = prove
 (`!k:num->A->bool v d a b i ts j n labels t f x.
    oc_sizes k /\ v d a = lh_top k /\ v (lh_push (lh_star k) d) b = lh_bot k
    ==> ~(lh_el k (v d a) = {}) /\
        lh_ports k v d [lh_branch i [a;b] ts] j x = {} /\
        lh_first_view k v d labels n t [lh_branch i [a;b] ts] = lh_top k /\
        lh_assemble k v d [lh_branch i [a;b] ts] j x f F = [lh_star k]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_PORTS; LH_SLOT_CASE; LH_FIRST_VIEW; LH_ASSEMBLE] THEN
  ASM_SIMP_TAC[LH_TWO_INPUTS_BLOCKED; IMAGE_CLAUSES; UNION_EMPTY; LH_EL_POINTS;
    LH_CURRY_INPUTS; LH_LAM; IN_SING; NOT_IN_EMPTY] THEN
  ASM_MESON_TAC[LH_TWO_INPUTS_BLOCKED; LH_EL_POINTS; IN_SING; NOT_IN_EMPTY]);;

(* A visit with one argument headed by the current family registers
   precisely the written key, even when its index reduces. *)
let LH_SHARED_VISIT = prove
 (`!e p q fs us i j x.
    (@gs. lh_older e i gs) = fs /\ lh_older e i fs /\ LENGTH (lh_pars (HD fs)) = 1
    ==> MAP lh_hit_key (FST (lh_visit e [j] p q 0 i us
         [lh_apply (lh_const_tm j []) x] [lh_apply (lh_const_tm j []) x])) =
        [lh_nested fs us [lh_apply (lh_const_tm j []) x]]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF; LENGTH; LH_FIRST_N;
    ARITH_RULE `1 = SUC 0`; list_of_seq; APPEND; EL; HD; ALL; LH_ABSENT; MEM;
    LE_REFL; MAP; LH_HIT_KEY; ARITH_RULE `j - 0 = j`; GSYM I_DEF; LH_RENAME_ID]);;

let LH_SHARED_ROUTE = prove
 (`!fs us i a x xs:A list.
    let arg = \y. lh_apply (lh_const_tm i []) y in
    let key = \y. lh_nested fs us [arg y] in
    let keys = [key x; key (lh_apply (lh_lam_tm a (lh_var 0)) x); key x] in
    let route = \j. (if EL j keys = HD (lh_firsts keys) then 0 else 1) in
    LENGTH (lh_firsts keys) = 2 /\
    MAP (lh_input_at lh_shared_rules (2,xs)) [0;1;2] =
      MAP (\j. route j,xs) [0;1;2]`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`fs:lh_family list`;`us:lh_level list`;`a:lh_term`;`x:lh_term`] LH_TWO_KEYS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; injectivity "lh_instance"; CONS_11] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(lh_apply (lh_lam_tm a (lh_var 0)) x = x)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_FIRSTS; ITLIST; FILTER; injectivity "lh_instance"; CONS_11; LH_TERM_INJ;
    LENGTH; LH_SHARED_RULES; LH_INPUT_AT; MAP; HD; EL; TL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[ARITH_RULE `2 = SUC (SUC 0)`; ARITH_RULE `1 = SUC 0`;
    EL; HD; TL; LH_TERM_INJ; injectivity "lh_instance"; CONS_11]);;
