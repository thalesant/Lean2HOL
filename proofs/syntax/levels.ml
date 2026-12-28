(* Source section 1. Scope is checked separately from evaluation. A total
   assignment can therefore also be used on a subexpression of a claim. *)
let LH_LEVEL_INDUCT,LH_LEVEL_RECURSION = define_type
 "lh_level = lh_zero
           | lh_param num
           | lh_succ lh_level
           | lh_max lh_level lh_level
           | lh_imax_expr lh_level lh_level";;

let LH_LEVEL_INJ = injectivity "lh_level";;
let LH_LEVEL_DISTINCT = distinctness "lh_level";;

let LH_LEVAL = new_recursive_definition LH_LEVEL_RECURSION
 `(!r. lh_leval r lh_zero = 0) /\
  (!r i. lh_leval r (lh_param i) = r i) /\
  (!r u. lh_leval r (lh_succ u) = SUC (lh_leval r u)) /\
  (!r u v. lh_leval r (lh_max u v) = MAX (lh_leval r u) (lh_leval r v)) /\
  (!r u v. lh_leval r (lh_imax_expr u v) = lh_imax (lh_leval r u) (lh_leval r v))`;;

let LH_LSUB = new_recursive_definition LH_LEVEL_RECURSION
 `(!s. lh_lsub s lh_zero = lh_zero) /\
  (!s i. lh_lsub s (lh_param i) = s i) /\
  (!s u. lh_lsub s (lh_succ u) = lh_succ (lh_lsub s u)) /\
  (!s u v. lh_lsub s (lh_max u v) = lh_max (lh_lsub s u) (lh_lsub s v)) /\
  (!s u v. lh_lsub s (lh_imax_expr u v) = lh_imax_expr (lh_lsub s u) (lh_lsub s v))`;;

let LH_LVARS = new_recursive_definition LH_LEVEL_RECURSION
 `lh_lvars lh_zero = ({}:num->bool) /\
  (!i. lh_lvars (lh_param i) = {i}) /\
  (!u. lh_lvars (lh_succ u) = lh_lvars u) /\
  (!u v. lh_lvars (lh_max u v) = lh_lvars u UNION lh_lvars v) /\
  (!u v. lh_lvars (lh_imax_expr u v) = lh_lvars u UNION lh_lvars v)`;;

let LH_LEVAL_UNIQUE = prove
 (`!r f. f lh_zero = 0 /\ (!i. f (lh_param i) = r i) /\
         (!u. f (lh_succ u) = SUC (f u)) /\
         (!u v. f (lh_max u v) = MAX (f u) (f v)) /\
         (!u v. f (lh_imax_expr u v) = lh_imax (f u) (f v))
         ==> f = lh_leval r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[FUN_EQ_THM] THEN
  MATCH_MP_TAC LH_LEVEL_INDUCT THEN ASM_SIMP_TAC[LH_LEVAL]);;

let LH_LEVAL_SUB = prove
 (`!u s r. lh_leval r (lh_lsub s u) = lh_leval (lh_leval r o s) u`,
  MATCH_MP_TAC LH_LEVEL_INDUCT THEN SIMP_TAC[LH_LSUB; LH_LEVAL; o_THM]);;

let LH_LSUB_ID = prove
 (`!u. lh_lsub lh_param u = u`,
  MATCH_MP_TAC LH_LEVEL_INDUCT THEN SIMP_TAC[LH_LSUB]);;

let LH_LSUB_COMPOSE = prove
 (`!u s t. lh_lsub t (lh_lsub s u) = lh_lsub (lh_lsub t o s) u`,
  MATCH_MP_TAC LH_LEVEL_INDUCT THEN SIMP_TAC[LH_LSUB; o_THM]);;

let LH_LVARS_FINITE = prove
 (`!u. FINITE (lh_lvars u)`,
  MATCH_MP_TAC LH_LEVEL_INDUCT THEN
  SIMP_TAC[LH_LVARS; FINITE_EMPTY; FINITE_SING; FINITE_UNION]);;

let LH_LVARS_SUB = prove
 (`!u s i. i IN lh_lvars (lh_lsub s u) <=>
            ?j. j IN lh_lvars u /\ i IN lh_lvars (s j)`,
  MATCH_MP_TAC LH_LEVEL_INDUCT THEN
  SIMP_TAC[LH_LSUB; LH_LVARS; IN_UNION; IN_SING; NOT_IN_EMPTY] THEN MESON_TAC[]);;

let LH_LEVAL_AGREE = prove
 (`!u r q. (!i. i IN lh_lvars u ==> r i = q i) ==> lh_leval r u = lh_leval q u`,
  MATCH_MP_TAC LH_LEVEL_INDUCT THEN
  REWRITE_TAC[LH_LEVAL; LH_LVARS; IN_UNION; IN_SING] THEN
  MESON_TAC[]);;

let LH_LSUB_AGREE = prove
 (`!u s t. (!i. i IN lh_lvars u ==> s i = t i) ==> lh_lsub s u = lh_lsub t u`,
  MATCH_MP_TAC LH_LEVEL_INDUCT THEN
  REWRITE_TAC[LH_LSUB; LH_LVARS; IN_UNION; IN_SING] THEN MESON_TAC[]);;

(* Equality and ordering quantify over all assignments, including zeros. *)
let LH_LEQUIV = new_definition
 `lh_lequiv u v <=> !r. lh_leval r u = lh_leval r v`;;

let LH_LLE = new_definition
 `lh_lle u v <=> !r. lh_leval r u <= lh_leval r v`;;

let LH_LEQUIV_EQUIVALENCE = prove
 (`(!u. lh_lequiv u u) /\ (!u v. lh_lequiv u v ==> lh_lequiv v u) /\
   (!u v w. lh_lequiv u v /\ lh_lequiv v w ==> lh_lequiv u w)`,
  REWRITE_TAC[LH_LEQUIV] THEN MESON_TAC[]);;

let LH_LEQUIV_CONG = prove
 (`!u v a b. lh_lequiv u v /\ lh_lequiv a b
     ==> lh_lequiv (lh_succ u) (lh_succ v) /\
         lh_lequiv (lh_max u a) (lh_max v b) /\
         lh_lequiv (lh_imax_expr u a) (lh_imax_expr v b)`,
  SIMP_TAC[LH_LEQUIV; LH_LEVAL]);;

let LH_LLE_ORDER = prove
 (`(!u. lh_lle u u) /\ (!u v w. lh_lle u v /\ lh_lle v w ==> lh_lle u w) /\
   (!u v. lh_lequiv u v <=> lh_lle u v /\ lh_lle v u)`,
  REWRITE_TAC[LH_LLE; LH_LEQUIV] THEN MESON_TAC[LE_REFL; LE_TRANS; LE_ANTISYM]);;

let LH_LCOMPARE_SUB = prove
 (`!u v s. (lh_lequiv u v ==> lh_lequiv (lh_lsub s u) (lh_lsub s v)) /\
           (lh_lle u v ==> lh_lle (lh_lsub s u) (lh_lsub s v))`,
  SIMP_TAC[LH_LLE; LH_LEQUIV; LH_LEVAL_SUB]);;

let LH_LSUB_CONG = prove
 (`!u s t. (!i. i IN lh_lvars u ==> lh_lequiv (s i) (t i))
           ==> lh_lequiv (lh_lsub s u) (lh_lsub t u)`,
  REWRITE_TAC[LH_LEQUIV; LH_LEVAL_SUB] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_LEVAL_AGREE THEN ASM_SIMP_TAC[o_THM]);;

let LH_IMAX_NEST = prove
 (`!u v. lh_lequiv (lh_imax_expr u v) (lh_imax_expr (lh_imax_expr u v) v)`,
  REWRITE_TAC[LH_LEQUIV; LH_LEVAL; LH_IMAX] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;
