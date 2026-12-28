(* A context or telescope is an lh_entry list, oldest first. A local
   definition has a type and a value in the same preceding context. *)
let LH_ENTRY_INDUCT,LH_ENTRY_RECURSION = define_type
 "lh_entry = lh_assume lh_term | lh_define lh_term lh_term";;

let LH_ENTRY_INJ = injectivity "lh_entry";;
let LH_ENTRY_DISTINCT = distinctness "lh_entry";;

let LH_EMAP = new_recursive_definition LH_ENTRY_RECURSION
 `(!f a. lh_emap f (lh_assume a) = lh_assume (f a)) /\
  (!f a v. lh_emap f (lh_define a v) = lh_define (f a) (f v))`;;

let LH_ENTRY_SCOPE = new_recursive_definition LH_ENTRY_RECURSION
 `(!n a. lh_entry_scope n (lh_assume a) <=> lh_scope n a) /\
  (!n a v. lh_entry_scope n (lh_define a v) <=> lh_scope n a /\ lh_scope n v)`;;

let LH_ENTRY_PARAMS = new_recursive_definition LH_ENTRY_RECURSION
 `(!a. lh_entry_params (lh_assume a) = lh_params a) /\
  (!a v. lh_entry_params (lh_define a v) = lh_params a UNION lh_params v)`;;

let LH_BIND = new_recursive_definition LH_ENTRY_RECURSION
 `(!a b. lh_bind (lh_assume a) b = lh_pi_tm a b) /\
  (!a v b. lh_bind (lh_define a v) b = lh_let a v b)`;;

let LH_ENTRY_PARAMS_FINITE = prove
 (`!e. FINITE (lh_entry_params e)`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN
  SIMP_TAC[LH_ENTRY_PARAMS; LH_PARAMS_FINITE; FINITE_UNION]);;

let LH_ENTRY_SUB_ID = prove
 (`!e. lh_emap (lh_sub lh_var) e = e`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_EMAP; LH_SUB_ID]);;

let LH_ENTRY_SUB_COMPOSE = prove
 (`!e s q. lh_emap (lh_sub q) (lh_emap (lh_sub s) e) =
           lh_emap (lh_sub (lh_sub q o s)) e`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_EMAP; LH_SUB_COMPOSE]);;

let LH_ENTRY_MAP_SUB = prove
 (`!e s p. lh_emap (lh_map_levels p) (lh_emap (lh_sub s) e) =
           lh_emap (lh_sub (lh_map_levels p o s)) (lh_emap (lh_map_levels p) e)`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_EMAP; LH_SUB_MAP]);;

let LH_ENTRY_SUB_SCOPE = prove
 (`!e n m s. lh_entry_scope n e /\ lh_sub_ok n m s
             ==> lh_entry_scope m (lh_emap (lh_sub s) e)`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_ENTRY_SCOPE; LH_EMAP] THEN
  MESON_TAC[LH_SUB_SCOPE]);;

let LH_ENTRY_MAP_SCOPE = prove
 (`!e n p. lh_entry_scope n (lh_emap (lh_map_levels p) e) <=> lh_entry_scope n e`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_ENTRY_SCOPE; LH_EMAP; LH_MAP_LEVELS_SCOPE]);;

let LH_ENTRY_WEAKEN = prove
 (`!e n d. lh_entry_scope n e ==> lh_entry_scope (d+n) (lh_emap (lh_weaken d) e)`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN SIMP_TAC[LH_ENTRY_SCOPE; LH_EMAP; LH_WEAKEN_SCOPE]);;

let LH_ENTRY_WEAKEN_ADD = prove
 (`!e d j. lh_emap (lh_weaken j) (lh_emap (lh_weaken d) e) =
           lh_emap (lh_weaken (j+d)) e`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_EMAP; LH_WEAKEN_ADD]);;

let LH_BIND_SCOPE = prove
 (`!e n b. lh_scope n (lh_bind e b) <=> lh_entry_scope n e /\ lh_scope (SUC n) b`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_ENTRY_SCOPE; LH_BIND; LH_SCOPE] THEN
  MESON_TAC[]);;

let LH_BIND_SUB = prove
 (`!e s b. lh_sub s (lh_bind e b) = lh_bind (lh_emap (lh_sub s) e) (lh_sub (lh_lift s) b)`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_BIND; LH_SUB; LH_EMAP]);;

let LH_BIND_MAP = prove
 (`!e p b. lh_map_levels p (lh_bind e b) =
           lh_bind (lh_emap (lh_map_levels p) e) (lh_map_levels p b)`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_BIND; LH_MAP_LEVELS; LH_EMAP]);;

(* The lookup relation guards EL. In the newest context the variable's
   own binder counts as one of the intervening binders. *)
let LH_LOCAL = new_definition
 `lh_local es i e <=>
    i < LENGTH es /\ e = lh_emap (lh_weaken (SUC i)) (EL i (REVERSE es))`;;

let LH_LOCAL_LAST = prove
 (`!es e a. lh_local (APPEND es [e]) 0 a <=> a = lh_emap (lh_weaken 1) e`,
  REWRITE_TAC[LH_LOCAL; LENGTH_APPEND; LENGTH; REVERSE_APPEND; REVERSE; APPEND;
              EL; HD; ADD_CLAUSES; LT_0; ONE]);;

let LH_LOCAL_PREV = prove
 (`!es e i a. lh_local (APPEND es [e]) (SUC i) a <=>
               ?b. lh_local es i b /\ a = lh_emap (lh_weaken 1) b`,
  REWRITE_TAC[LH_LOCAL; LENGTH_APPEND; LENGTH; REVERSE_APPEND; REVERSE; APPEND;
              EL; TL; ADD_CLAUSES; LT_SUC; ONE] THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `lh_emap (lh_weaken (SUC i)) (EL i (REVERSE es))` THEN
    ASM_REWRITE_TAC[LH_ENTRY_WEAKEN_ADD; ADD_CLAUSES];
    DISCH_THEN(X_CHOOSE_THEN `b:lh_entry` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[LH_ENTRY_WEAKEN_ADD; ADD_CLAUSES]]);;
