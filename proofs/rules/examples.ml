(* Rule 0 asks about every natural number. SUC n constructs the nth
   natural. (1,0) and (0,0) share a value but are different conclusions. *)
let LH_OMEGA_RULES = new_definition
 `lh_omega_rules = lh_rules (:num)
    (\w. if w = 0 then (1,0) else (0,PRE w))
    (\w. if w = 0 then (:num) else if w = SUC 0 then {} else {0})
    (\w p. if w = 0 then (0,p) else (0,PRE (PRE w)))`;;

let LH_OMEGA_ROWS = prove
 (`lh_out lh_omega_rules 0 = (1,0) /\
   lh_positions lh_omega_rules 0 = (:num) /\
   (!p. lh_input_at lh_omega_rules 0 p = (0,p)) /\
   (!n. lh_out lh_omega_rules (SUC n) = (0,n)) /\
   lh_positions lh_omega_rules (SUC 0) = {} /\
   (!n. lh_positions lh_omega_rules (SUC (SUC n)) = {0}) /\
   (!n p. lh_input_at lh_omega_rules (SUC (SUC n)) p = (0,n)) /\
   (!w. lh_enabled lh_omega_rules w)`,
  REWRITE_TAC[LH_OMEGA_RULES; LH_ENABLED; LH_OUT; LH_POSITIONS; LH_INPUT_AT;
              NOT_SUC; SUC_INJ; PRE; REWRITE_RULE[IN] IN_UNIV]);;

let LH_OMEGA_NAT = prove
 (`!n. lh_applicable lh_omega_rules (SUC n) /\ (0,n) IN lh_generated lh_omega_rules`,
  INDUCT_TAC THEN
  (MATCH_MP_TAC (TAUT `(p ==> q) /\ p ==> p /\ q`) THEN CONJ_TAC) THENL
   [MESON_TAC[LH_GENERATED_INTRO; LH_OMEGA_ROWS];
    REWRITE_TAC[LH_APPLICABLE; LH_OMEGA_ROWS; NOT_IN_EMPTY];
    MESON_TAC[LH_GENERATED_INTRO; LH_OMEGA_ROWS];
    ASM_REWRITE_TAC[LH_APPLICABLE; LH_OMEGA_ROWS]]);;

let LH_OMEGA_ROOT = prove
 (`lh_applicable lh_omega_rules 0 /\
   INFINITE (lh_positions lh_omega_rules 0) /\ (1,0) IN lh_generated lh_omega_rules`,
  SUBGOAL_THEN `lh_applicable lh_omega_rules 0` ASSUME_TAC THENL
   [REWRITE_TAC[LH_APPLICABLE; LH_OMEGA_ROWS; LH_OMEGA_NAT];
    MP_TAC(ISPECL [`lh_omega_rules`;`0`] LH_GENERATED_INTRO) THEN
    ASM_REWRITE_TAC[LH_OMEGA_ROWS; num_INFINITE]]);;

let LH_OMEGA_MOTIVE = new_definition
 `lh_omega_motive (i:num,n:num) = if i = 0 then {n} else (:num)`;;

let LH_OMEGA_METHOD = new_definition
 `lh_omega_method w (a:num->num) =
    if w = 0 then (if !p. a p = p then 7 else 0)
    else if w = SUC 0 then 0 else SUC (a 0)`;;

let LH_OMEGA_METHODS = prove
 (`lh_methods lh_omega_rules lh_omega_motive lh_omega_method`,
  REWRITE_TAC[LH_METHODS; LH_LEGAL_ANSWERS] THEN CONJ_TAC THEN
  X_GEN_TAC `w:num` THEN MP_TAC(SPEC `w:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `n:num` (fun th -> SUBST1_TAC th THEN
       MP_TAC(SPEC `n:num` num_CASES) THEN
       DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `j:num` SUBST1_TAC))))) THEN
  REWRITE_TAC[LH_OMEGA_METHOD; LH_OMEGA_MOTIVE; LH_OMEGA_ROWS; NOT_SUC;
              SUC_INJ; IN_SING; IN_UNIV; ONE] THEN MESON_TAC[]);;

let LH_OMEGA_COMPATIBLE = prove
 (`lh_compatible lh_omega_rules lh_omega_motive lh_omega_method`,
  MATCH_MP_TAC LH_INJECTIVE_COMPATIBLE THEN REWRITE_TAC[LH_OMEGA_METHODS] THEN
  MAP_EVERY X_GEN_TAC [`w:num`;`u:num`] THEN
  MP_TAC(SPEC `w:num` num_CASES) THEN MP_TAC(SPEC `u:num` num_CASES) THEN
  REPEAT(DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (CHOOSE_THEN SUBST1_TAC))) THEN
  REWRITE_TAC[LH_OMEGA_ROWS; PAIR_EQ; ONE; NOT_SUC; SUC_INJ] THEN MESON_TAC[]);;

let LH_OMEGA_ANSWER = new_definition
 `lh_omega_answer = lh_answer lh_omega_rules lh_omega_motive lh_omega_method`;;

let LH_OMEGA_EQUATIONS = prove
 (`lh_omega_answer (0,0) = 0 /\
   (!n. lh_omega_answer (0,SUC n) = SUC (lh_omega_answer (0,n))) /\
   lh_omega_answer (1,0) = (if !p. lh_omega_answer (0,p) = p then 7 else 0)`,
  let row = ISPECL [`lh_omega_rules`;`lh_omega_motive`;`lh_omega_method`]
                   LH_ANSWER_ROW in
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC `SUC 0` row);
    GEN_TAC THEN MP_TAC(SPEC `SUC(SUC n)` row);
    MP_TAC(SPEC `0` row)] THEN
  REWRITE_TAC[LH_OMEGA_METHODS; LH_OMEGA_COMPATIBLE; LH_OMEGA_ROOT;
              LH_OMEGA_NAT; LH_OMEGA_ROWS; LH_OMEGA_METHOD; LH_OMEGA_ANSWER;
              NOT_SUC; SUC_INJ; o_THM]);;

let LH_OMEGA_COMPUTATION = prove
 (`(!n. lh_omega_answer (0,n) = n) /\ lh_omega_answer (1,0) = 7`,
  SUBGOAL_THEN `!n. lh_omega_answer (0,n) = n` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[LH_OMEGA_EQUATIONS];
    ASM_REWRITE_TAC[LH_OMEGA_EQUATIONS]]);;

(* Two rules have exactly the same conclusion. F seeds the relation.
   T has two distinct positions, both referring to that conclusion. *)
let LH_ERASED = new_definition
 `lh_erased (k:num->A->bool) = lh_rules (:bool) (\w. (0,lh_star k))
    (\w. if w then (:bool) else {}) (\w (p:bool). (0,lh_star k))`;;

let LH_ERASED_ROWS = prove
 (`!k:num->A->bool.
    (!w. lh_out (lh_erased k) w = (0,lh_star k)) /\
    (!w p. lh_input_at (lh_erased k) w p = (0,lh_star k)) /\
    lh_positions (lh_erased k) F = {} /\ lh_positions (lh_erased k) T = (:bool) /\
    (!w. lh_enabled (lh_erased k) w)`,
  REWRITE_TAC[LH_ERASED; LH_OUT; LH_POSITIONS; LH_INPUT_AT; LH_ENABLED;
              REWRITE_RULE[IN] IN_UNIV]);;

let LH_ERASED_APPLIES = prove
 (`!k:num->A->bool. (0,lh_star k) IN lh_generated (lh_erased k) /\
                    (!w. lh_applicable (lh_erased k) w)`,
  GEN_TAC THEN MP_TAC(ISPECL [`lh_erased (k:num->A->bool)`;`F`] LH_GENERATED_INTRO) THEN
  REWRITE_TAC[LH_APPLICABLE; LH_ERASED_ROWS; NOT_IN_EMPTY] THEN SIMP_TAC[]);;

let LH_ERASED_METHOD = new_definition
 `lh_erased_method (k:num->A->bool) w (a:bool->A) =
    if w then a F else lh_star k`;;

let LH_ERASED_METHODS = prove
 (`!k:num->A->bool. oc_sizes k ==>
    lh_methods (lh_erased k) (\q. lh_el k (lh_top k)) (lh_erased_method k)`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LH_METHODS; LH_ERASED_METHOD; LH_LEGAL_ANSWERS;
               LH_EL_POINTS; IN_SING] THEN
  CONJ_TAC THEN X_GEN_TAC `w:bool` THEN BOOL_CASES_TAC `w:bool` THEN
  REWRITE_TAC[FORALL_BOOL_THM; LH_ERASED_ROWS; IN_UNIV; NOT_IN_EMPTY] THEN
  MESON_TAC[]);;

let LH_ERASED_COMPATIBLE = prove
 (`!k:num->A->bool. oc_sizes k ==>
    lh_compatible (lh_erased k) (\q. lh_el k (lh_top k)) (lh_erased_method k)`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`k:num->A->bool`; `lh_erased (k:num->A->bool)`;
    `\q:num#A. lh_top (k:num->A->bool)`; `lh_erased_method (k:num->A->bool)`]
    LH_PROOF_COMPATIBLE)) THEN
  ASM_SIMP_TAC[LH_ERASED_METHODS; LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT]);;

let LH_ERASED_EQUATIONS = prove
 (`!k:num->A->bool. oc_sizes k ==>
    let f = lh_answer (lh_erased k) (\q. lh_el k (lh_top k)) (lh_erased_method k) in
    f (0,lh_star k) = lh_star k /\
    (!w. f (0,lh_star k) = lh_erased_method k w (f o lh_input_at (lh_erased k) w)) /\
    (f o lh_input_at (lh_erased k) T) F = (f o lh_input_at (lh_erased k) T) T`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`lh_erased (k:num->A->bool)`; `\q:num#A. lh_el (k:num->A->bool) (lh_top k)`;
                 `lh_erased_method (k:num->A->bool)`] LH_ANSWER_ROW) THEN
  ASM_SIMP_TAC[LET_DEF; LET_END_DEF; LH_ERASED_METHODS; LH_ERASED_COMPATIBLE;
               LH_ERASED_APPLIES; LH_ERASED_ROWS; o_THM] THEN
  DISCH_THEN(fun th -> MP_TAC (REWRITE_RULE[LH_ERASED_METHOD] (SPEC `F` th)) THEN
    MP_TAC th) THEN MESON_TAC[]);;

(* Legal and extensional, but incompatible. Selecting a favourite rule
   cannot produce a function satisfying both equations. *)
let LH_CONFLICT = prove
 (`!k:num->A->bool.
    lh_methods (lh_erased k) (\q. (:bool)) (\w a. w) /\
    ~lh_compatible (lh_erased k) (\q. (:bool)) (\w a. w) /\
    ~(?f. lh_solves (lh_erased k) (\q. (:bool)) (\w a. w) f)`,
  REWRITE_TAC[LH_METHODS; LH_COMPATIBLE; LH_LEGAL_ANSWERS; LH_SOLVES;
              LH_ERASED_APPLIES; LH_ERASED_ROWS; IN_UNIV] THEN
  GEN_TAC THEN CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o SPECL [`T`;`F`;`\p:bool. T`;`\p:bool. T`]) THEN
    REWRITE_TAC[];
    MESON_TAC[]]);;
