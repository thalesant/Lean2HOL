(* Simultaneous substitutions. The parameter to lh_push is the new
   innermost value. Its tail is indexed in the preceding context. *)
let LH_PUSH = new_recursive_definition num_RECURSION
 `(!x:A f:num->A. lh_push x f 0 = x) /\
  (!x:A f:num->A i. lh_push x f (SUC i) = f i)`;;

let LH_LIFT = new_definition
 `lh_lift s = lh_push (lh_var 0) (lh_rename SUC o s)`;;

let LH_LIFT_CLAUSES = prove
 (`(!s. lh_lift s 0 = lh_var 0) /\
   (!s i. lh_lift s (SUC i) = lh_rename SUC (s i))`,
  REWRITE_TAC[LH_LIFT; LH_PUSH; o_THM]);;

let LH_SUB = new_recursive_definition LH_TERM_RECURSION
 `(!s i. lh_sub s (lh_var i) = s i) /\
  (!s u. lh_sub s (lh_sort_tm u) = lh_sort_tm u) /\
  (!s c us. lh_sub s (lh_const_tm c us) = lh_const_tm c us) /\
  (!s f x. lh_sub s (lh_apply f x) = lh_apply (lh_sub s f) (lh_sub s x)) /\
  (!s a b. lh_sub s (lh_lam_tm a b) =
           lh_lam_tm (lh_sub s a) (lh_sub (lh_lift s) b)) /\
  (!s a b. lh_sub s (lh_pi_tm a b) =
           lh_pi_tm (lh_sub s a) (lh_sub (lh_lift s) b)) /\
  (!s a v b. lh_sub s (lh_let a v b) =
             lh_let (lh_sub s a) (lh_sub s v) (lh_sub (lh_lift s) b)) /\
  (!s c i t. lh_sub s (lh_proj_tm c i t) = lh_proj_tm c i (lh_sub s t)) /\
  (!s j. lh_sub s (lh_numeral j) = lh_numeral j) /\
  (!s bs. lh_sub s (lh_string bs) = lh_string bs)`;;

let LH_LIFT_ID = prove
 (`lh_lift lh_var = lh_var`,
  REWRITE_TAC[LH_NUM_EXT; LH_LIFT_CLAUSES; LH_RENAME]);;

let LH_SUB_ID = prove
 (`!t. lh_sub lh_var t = t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_SUB; LH_LIFT_ID]);;

let LH_LIFT_REN = prove
 (`!r. lh_lift (lh_var o r) = lh_var o lh_rup r`,
  REWRITE_TAC[LH_NUM_EXT; LH_LIFT_CLAUSES; LH_RUP; LH_RENAME; o_THM]);;

let LH_RENAME_AS_SUB = prove
 (`!t r. lh_rename r t = lh_sub (lh_var o r) t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_SUB; LH_RENAME; LH_LIFT_REN; o_THM]);;

let LH_LIFT_PRE = prove
 (`!s r:num->num. lh_lift (s o r) = lh_lift s o lh_rup r`,
  REWRITE_TAC[LH_NUM_EXT; LH_LIFT_CLAUSES; LH_RUP; o_THM]);;

let LH_SUB_RENAME = prove
 (`!t s r. lh_sub s (lh_rename r t) = lh_sub (s o r) t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_RENAME; LH_SUB; LH_LIFT_PRE; o_THM]);;

let LH_RUP_SUC = prove
 (`!r. lh_rup r o SUC = SUC o r`,
  REWRITE_TAC[FUN_EQ_THM; LH_RUP; o_THM]);;

let LH_LIFT_POST = prove
 (`!r s. lh_lift (lh_rename r o s) = lh_rename (lh_rup r) o lh_lift s`,
  REWRITE_TAC[LH_NUM_EXT; LH_LIFT_CLAUSES; LH_RUP; o_THM; LH_RENAME;
              LH_RENAME_COMPOSE; LH_RUP_SUC]);;

let LH_RENAME_SUB = prove
 (`!t s r. lh_rename r (lh_sub s t) = lh_sub (lh_rename r o s) t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_SUB; LH_RENAME; LH_LIFT_POST; o_THM]);;

let LH_LIFT_SUC = prove
 (`!s. lh_lift s o SUC = lh_rename SUC o s`,
  REWRITE_TAC[FUN_EQ_THM; LH_LIFT_CLAUSES; o_THM]);;

let LH_LIFT_SHIFT = prove
 (`!t s. lh_sub (lh_lift s) (lh_rename SUC t) = lh_rename SUC (lh_sub s t)`,
  REWRITE_TAC[LH_SUB_RENAME; LH_LIFT_SUC; LH_RENAME_SUB]);;

let LH_LIFT_COMPOSE = prove
 (`!s q. lh_lift (lh_sub q o s) = lh_sub (lh_lift q) o lh_lift s`,
  REWRITE_TAC[LH_NUM_EXT; LH_LIFT_CLAUSES; LH_SUB; o_THM; LH_LIFT_SHIFT]);;

let LH_SUB_COMPOSE = prove
 (`!t s q. lh_sub q (lh_sub s t) = lh_sub (lh_sub q o s) t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_SUB; LH_LIFT_COMPOSE; o_THM]);;

let LH_LIFT_MAP = prove
 (`!s p. lh_lift (lh_map_levels p o s) = lh_map_levels p o lh_lift s`,
  REWRITE_TAC[LH_NUM_EXT; o_THM; LH_LIFT_CLAUSES; LH_RENAME_MAP; LH_MAP_LEVELS]);;

let LH_SUB_MAP = prove
 (`!t s p. lh_map_levels p (lh_sub s t) =
           lh_sub (lh_map_levels p o s) (lh_map_levels p t)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_MAP_LEVELS; LH_SUB; LH_LIFT_MAP; o_THM]);;

let LH_SUB_INST = prove
 (`!t s p. lh_inst p (lh_sub s t) = lh_sub (lh_inst p o s) (lh_inst p t)`,
  REWRITE_TAC[LH_INST; LH_SUB_MAP]);;

let LH_SUB_GROUND = prove
 (`!t s r. lh_ground r (lh_sub s t) = lh_sub (lh_ground r o s) (lh_ground r t)`,
  REWRITE_TAC[LH_GROUND; LH_SUB_MAP]);;

(* Opening a body removes one binder. *)
let LH_PLUG = new_definition
 `lh_plug x = lh_sub (lh_push x lh_var)`;;

let LH_PUSH_SUC = prove
 (`!x:A f:num->A. lh_push x f o SUC = f`,
  REWRITE_TAC[FUN_EQ_THM; LH_PUSH; o_THM]);;

let LH_PLUG_SHIFT = prove
 (`!x t. lh_plug x (lh_rename SUC t) = t`,
  REWRITE_TAC[LH_PLUG; LH_SUB_RENAME; LH_PUSH_SUC; LH_SUB_ID]);;

let LH_SUB_PUSH = prove
 (`!s x. lh_sub s o lh_push x lh_var =
         lh_plug (lh_sub s x) o lh_lift s`,
  REWRITE_TAC[LH_NUM_EXT; o_THM; LH_PUSH; LH_LIFT_CLAUSES; LH_PLUG_SHIFT;
              LH_SUB] THEN REWRITE_TAC[LH_PLUG; LH_SUB; LH_PUSH]);;

let LH_SUB_PLUG = prove
 (`!t s x. lh_sub s (lh_plug x t) = lh_plug (lh_sub s x) (lh_sub (lh_lift s) t)`,
  REWRITE_TAC[LH_PLUG; LH_SUB_COMPOSE; LH_SUB_PUSH]);;

let LH_MAP_PLUG = prove
 (`!t p x. lh_map_levels p (lh_plug x t) =
           lh_plug (lh_map_levels p x) (lh_map_levels p t)`,
  REWRITE_TAC[LH_PLUG; LH_SUB_MAP] THEN REPEAT GEN_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[LH_NUM_EXT; o_THM; LH_MAP_LEVELS; LH_PUSH]);;
