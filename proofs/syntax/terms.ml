(* The ten source forms of section 1. A resolved name is a natural
   number. Projections store only the family, field number and subject.
   Literals store natural numbers and raw lists of byte values. *)
let LH_TERM_INDUCT,LH_TERM_RECURSION = define_type
 "lh_term = lh_var num
          | lh_sort_tm lh_level
          | lh_const_tm num (lh_level list)
          | lh_apply lh_term lh_term
          | lh_lam_tm lh_term lh_term
          | lh_pi_tm lh_term lh_term
          | lh_let lh_term lh_term lh_term
          | lh_proj_tm num num lh_term
          | lh_numeral num
          | lh_string (num list)";;

let LH_TERM_INJ = injectivity "lh_term";;
let LH_TERM_DISTINCT = distinctness "lh_term";;

(* Index zero is the nearest binder. In let A v b, only b sees the
   new local definition. The local and universe scopes are independent. *)
let LH_SCOPE = new_recursive_definition LH_TERM_RECURSION
 `(!n i. lh_scope n (lh_var i) <=> i < n) /\
  (!n u. lh_scope n (lh_sort_tm u) <=> T) /\
  (!n c us. lh_scope n (lh_const_tm c us) <=> T) /\
  (!n f x. lh_scope n (lh_apply f x) <=> lh_scope n f /\ lh_scope n x) /\
  (!n a b. lh_scope n (lh_lam_tm a b) <=> lh_scope n a /\ lh_scope (SUC n) b) /\
  (!n a b. lh_scope n (lh_pi_tm a b) <=> lh_scope n a /\ lh_scope (SUC n) b) /\
  (!n a v b. lh_scope n (lh_let a v b) <=>
             lh_scope n a /\ lh_scope n v /\ lh_scope (SUC n) b) /\
  (!n c i t. lh_scope n (lh_proj_tm c i t) <=> lh_scope n t) /\
  (!n j. lh_scope n (lh_numeral j) <=> T) /\
  (!n bs. lh_scope n (lh_string bs) <=> T)`;;

let LH_USES = new_recursive_definition LH_TERM_RECURSION
 `(!i j. lh_uses i (lh_var j) <=> i = j) /\
  (!i u. lh_uses i (lh_sort_tm u) <=> F) /\
  (!i c us. lh_uses i (lh_const_tm c us) <=> F) /\
  (!i f x. lh_uses i (lh_apply f x) <=> lh_uses i f \/ lh_uses i x) /\
  (!i a b. lh_uses i (lh_lam_tm a b) <=> lh_uses i a \/ lh_uses (SUC i) b) /\
  (!i a b. lh_uses i (lh_pi_tm a b) <=> lh_uses i a \/ lh_uses (SUC i) b) /\
  (!i a v b. lh_uses i (lh_let a v b) <=>
             lh_uses i a \/ lh_uses i v \/ lh_uses (SUC i) b) /\
  (!i c j t. lh_uses i (lh_proj_tm c j t) <=> lh_uses i t) /\
  (!i j. lh_uses i (lh_numeral j) <=> F) /\
  (!i bs. lh_uses i (lh_string bs) <=> F)`;;

let LH_PARAMS = new_recursive_definition LH_TERM_RECURSION
 `(!i. lh_params (lh_var i) = ({}:num->bool)) /\
  (!u. lh_params (lh_sort_tm u) = lh_lvars u) /\
  (!c us. lh_params (lh_const_tm c us) = lh_collect lh_lvars us) /\
  (!f x. lh_params (lh_apply f x) = lh_params f UNION lh_params x) /\
  (!a b. lh_params (lh_lam_tm a b) = lh_params a UNION lh_params b) /\
  (!a b. lh_params (lh_pi_tm a b) = lh_params a UNION lh_params b) /\
  (!a v b. lh_params (lh_let a v b) = lh_params a UNION lh_params v UNION lh_params b) /\
  (!c i t. lh_params (lh_proj_tm c i t) = lh_params t) /\
  (!j. lh_params (lh_numeral j) = {}) /\
  (!bs. lh_params (lh_string bs) = {})`;;

let LH_PARAMS_FINITE = prove
 (`!t. FINITE (lh_params t)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_PARAMS; FINITE_UNION; FINITE_EMPTY; LH_LVARS_FINITE; LH_COLLECT_FINITE]);;

let LH_SCOPE_SUC = prove
 (`!b n. (!i. lh_uses i b ==> i < SUC n) <=> (!i. lh_uses (SUC i) b ==> i < n)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[LT_SUC];
    DISCH_TAC THEN X_GEN_TAC `j:num` THEN MP_TAC(SPEC `j:num` num_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `i:num` SUBST1_TAC)) THEN
    ASM_SIMP_TAC[LT_0; LT_SUC]]);;

let LH_SCOPE_USES = prove
 (`!t n. lh_scope n t <=> !i. lh_uses i t ==> i < n`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_SCOPE; LH_USES; LH_SCOPE_SUC] THEN
  MESON_TAC[]);;

let LH_SCOPE_MONO = prove
 (`!t n m. lh_scope n t /\ n <= m ==> lh_scope m t`,
  REWRITE_TAC[LH_SCOPE_USES] THEN MESON_TAC[LTE_TRANS]);;

(* Map the complete level at each sort and each constant argument.
   Written substitution and numerical specialization use different maps. *)
let LH_MAP_LEVELS = new_recursive_definition LH_TERM_RECURSION
 `(!p i. lh_map_levels p (lh_var i) = lh_var i) /\
  (!p u. lh_map_levels p (lh_sort_tm u) = lh_sort_tm (p u)) /\
  (!p c us. lh_map_levels p (lh_const_tm c us) = lh_const_tm c (MAP p us)) /\
  (!p f x. lh_map_levels p (lh_apply f x) = lh_apply (lh_map_levels p f) (lh_map_levels p x)) /\
  (!p a b. lh_map_levels p (lh_lam_tm a b) = lh_lam_tm (lh_map_levels p a) (lh_map_levels p b)) /\
  (!p a b. lh_map_levels p (lh_pi_tm a b) = lh_pi_tm (lh_map_levels p a) (lh_map_levels p b)) /\
  (!p a v b. lh_map_levels p (lh_let a v b) =
             lh_let (lh_map_levels p a) (lh_map_levels p v) (lh_map_levels p b)) /\
  (!p c i t. lh_map_levels p (lh_proj_tm c i t) = lh_proj_tm c i (lh_map_levels p t)) /\
  (!p j. lh_map_levels p (lh_numeral j) = lh_numeral j) /\
  (!p bs. lh_map_levels p (lh_string bs) = lh_string bs)`;;

let LH_MAP_LEVELS_ID = prove
 (`!t. lh_map_levels I t = t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_MAP_LEVELS; MAP_I; I_THM]);;

let LH_MAP_LEVELS_COMPOSE = prove
 (`!t p q. lh_map_levels q (lh_map_levels p t) = lh_map_levels (q o p) t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_MAP_LEVELS; MAP_o; o_THM]);;

let LH_MAP_LEVELS_SCOPE = prove
 (`!t p n. lh_scope n (lh_map_levels p t) <=> lh_scope n t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_MAP_LEVELS; LH_SCOPE]);;

let LH_MAP_LEVELS_USES = prove
 (`!t p i. lh_uses i (lh_map_levels p t) <=> lh_uses i t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_MAP_LEVELS; LH_USES]);;

let LH_INST = new_definition
 `lh_inst s = lh_map_levels (lh_lsub s)`;;

let LH_INST_ID = prove
 (`!t. lh_inst lh_param t = t`,
  SUBGOAL_THEN `lh_lsub lh_param = I` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LH_LSUB_ID; I_THM]; ASM_REWRITE_TAC[LH_INST; LH_MAP_LEVELS_ID]]);;

let LH_INST_COMPOSE = prove
 (`!t s q. lh_inst q (lh_inst s t) = lh_inst (lh_lsub q o s) t`,
  REWRITE_TAC[LH_INST; LH_MAP_LEVELS_COMPOSE] THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; LH_LSUB_COMPOSE]);;
