(* One table indexed by a disjoint union. Constant and literal entries
   are nullary, a projection takes just its subject, and external
   operation entries accept the selected operands of a signature. *)
let LH_SYMBOL_INDUCT,LH_SYMBOL_RECURSION = define_type
 "lh_symbol = lh_global num (num list) | lh_projection num num | lh_number num | lh_bytes (num list) | lh_operation num";;

let LH_SYMBOL_INJ = injectivity "lh_symbol";;
let LH_SYMBOL_DISTINCT = distinctness "lh_symbol";;

let LH_EVAL = new_recursive_definition LH_TERM_RECURSION
 `(!k:num->A->bool w r d i. lh_eval k w r d (lh_var i) = d i) /\
  (!k w r d u. lh_eval k w r d (lh_sort_tm u) = lh_sort k (lh_leval r u)) /\
  (!k w r d c us. lh_eval k w r d (lh_const_tm c us) =
     w (lh_global c (MAP (lh_leval r) us)) []) /\
  (!k w r d f x. lh_eval k w r d (lh_apply f x) =
     lh_app k (lh_eval k w r d f) (lh_eval k w r d x)) /\
  (!k w r d a b. lh_eval k w r d (lh_lam_tm a b) =
     lh_lam k (lh_eval k w r d a) (\x. lh_eval k w r (lh_push x d) b)) /\
  (!k w r d a b. lh_eval k w r d (lh_pi_tm a b) =
     lh_pi k (lh_eval k w r d a) (\x. lh_eval k w r (lh_push x d) b)) /\
  (!k w r d a v b. lh_eval k w r d (lh_let a v b) =
     lh_eval k w r (lh_push (lh_eval k w r d v) d) b) /\
  (!k w r d f i x. lh_eval k w r d (lh_proj_tm f i x) =
     w (lh_projection f i) [lh_eval k w r d x]) /\
  (!k w r d n. lh_eval k w r d (lh_numeral n) = w (lh_number n) []) /\
  (!k w r d bs. lh_eval k w r d (lh_string bs) = w (lh_bytes bs) [])`;;

let LH_PUSH_AGREE = prove
 (`!d e:num->A b x. (!i. lh_uses (SUC i) b ==> d i = e i)
     ==> !i. lh_uses i b ==> lh_push x d i = lh_push x e i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[LH_PUSH]);;

let LH_EVAL_FREE = prove
 (`!t k:num->A->bool w r d e.
     (!i. lh_uses i t ==> d i = e i)
     ==> lh_eval k w r d t = lh_eval k w r e t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_USES; LH_EVAL; FORALL_AND_THM;
    TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`] THEN
  REPEAT STRIP_TAC THEN
  TRY (MATCH_MP_TAC LH_LAM_CONG ORELSE MATCH_MP_TAC LH_PI_CONG) THEN
  ALL_TAC THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[LH_PUSH_AGREE];
    ASM_MESON_TAC[LH_PUSH_AGREE];
    SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d a1 = lh_eval k w r e a1` SUBST1_TAC
    THENL [ASM_MESON_TAC[]; FIRST_X_ASSUM MATCH_MP_TAC THEN
           MATCH_MP_TAC LH_PUSH_AGREE THEN ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[]]);;

let LH_EVAL_CLOSED = prove
 (`!t k:num->A->bool w r d e. lh_scope 0 t
     ==> lh_eval k w r d t = lh_eval k w r e t`,
  REWRITE_TAC[LH_SCOPE_USES; LT] THEN MESON_TAC[LH_EVAL_FREE]);;

let LH_PUSH_RENAME = prove
 (`!x:A d f. lh_push x d o lh_rup f = lh_push x (d o f)`,
  REWRITE_TAC[LH_NUM_EXT; o_THM; LH_RUP; LH_PUSH]);;

let LH_EVAL_RENAME = prove
 (`!t k:num->A->bool w r d f.
     lh_eval k w r d (lh_rename f t) = lh_eval k w r (d o f) t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_RENAME; LH_EVAL; LH_PUSH_RENAME; o_THM]);;

let LH_EVAL_WEAKEN = prove
 (`!t k:num->A->bool w r d x.
     lh_eval k w r (lh_push x d) (lh_weaken 1 t) = lh_eval k w r d t`,
  REWRITE_TAC[LH_WEAKEN_ONE; LH_EVAL_RENAME; LH_PUSH_SUC]);;

let LH_EVAL_LIFT = prove
 (`!k:num->A->bool w r d s x. lh_eval k w r (lh_push x d) o lh_lift s =
       lh_push x (lh_eval k w r d o s)`,
  REWRITE_TAC[LH_NUM_EXT; LH_LIFT_CLAUSES; o_THM; LH_EVAL;
              LH_PUSH; LH_EVAL_RENAME; LH_PUSH_SUC]);;

let LH_EVAL_SUB = prove
 (`!t k:num->A->bool w r d s.
     lh_eval k w r d (lh_sub s t) = lh_eval k w r (lh_eval k w r d o s) t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_SUB; LH_EVAL; LH_EVAL_LIFT; o_THM]);;

let LH_EVAL_PLUG = prove
 (`!k:num->A->bool w r d x b.
     lh_eval k w r d (lh_plug x b) =
     lh_eval k w r (lh_push (lh_eval k w r d x) d) b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_PLUG; LH_EVAL_SUB] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[LH_NUM_EXT; LH_PUSH; o_THM; LH_EVAL]);;

let LH_EVAL_INST = prove
 (`!t k:num->A->bool w r d s.
     lh_eval k w r d (lh_inst s t) = lh_eval k w (lh_leval r o s) d t`,
  REWRITE_TAC[LH_INST] THEN MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_MAP_LEVELS; LH_EVAL; LH_LEVAL_SUB; GSYM MAP_o; o_DEF; ETA_AX]);;

let LH_EVAL_GROUND = prove
 (`!t k:num->A->bool w r s d.
     lh_eval k w s d (lh_ground r t) = lh_eval k w r d t`,
  REWRITE_TAC[LH_GROUND] THEN MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_MAP_LEVELS; LH_EVAL; LH_NUMLEVEL_EVAL; GSYM MAP_o; o_DEF; ETA_AX]);;
