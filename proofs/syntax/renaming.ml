(* The new variable stays at zero. Every older variable has its
   distance increased both before and after a lifted renaming. *)
let LH_RUP = new_recursive_definition num_RECURSION
 `(!r:num->num. lh_rup r 0 = 0) /\
  (!r:num->num i. lh_rup r (SUC i) = SUC (r i))`;;

let LH_NUM_EXT = prove
 (`!f g:num->A. f = g <=> f 0 = g 0 /\ (!i. f (SUC i) = g (SUC i))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN INDUCT_TAC THEN ASM_REWRITE_TAC[]);;

let LH_RUP_ID = prove
 (`lh_rup I = I`,
  REWRITE_TAC[LH_NUM_EXT; LH_RUP; I_THM]);;

let LH_RUP_COMPOSE = prove
 (`!r q. lh_rup (q o r) = lh_rup q o lh_rup r`,
  REWRITE_TAC[LH_NUM_EXT; LH_RUP; o_THM]);;

let LH_RENAME = new_recursive_definition LH_TERM_RECURSION
 `(!r i. lh_rename r (lh_var i) = lh_var (r i)) /\
  (!r u. lh_rename r (lh_sort_tm u) = lh_sort_tm u) /\
  (!r c us. lh_rename r (lh_const_tm c us) = lh_const_tm c us) /\
  (!r f x. lh_rename r (lh_apply f x) = lh_apply (lh_rename r f) (lh_rename r x)) /\
  (!r a b. lh_rename r (lh_lam_tm a b) =
           lh_lam_tm (lh_rename r a) (lh_rename (lh_rup r) b)) /\
  (!r a b. lh_rename r (lh_pi_tm a b) =
           lh_pi_tm (lh_rename r a) (lh_rename (lh_rup r) b)) /\
  (!r a v b. lh_rename r (lh_let a v b) =
             lh_let (lh_rename r a) (lh_rename r v) (lh_rename (lh_rup r) b)) /\
  (!r c i t. lh_rename r (lh_proj_tm c i t) = lh_proj_tm c i (lh_rename r t)) /\
  (!r j. lh_rename r (lh_numeral j) = lh_numeral j) /\
  (!r bs. lh_rename r (lh_string bs) = lh_string bs)`;;

let LH_RENAME_ID = prove
 (`!t. lh_rename I t = t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_RENAME; LH_RUP_ID; I_THM]);;

let LH_RENAME_COMPOSE = prove
 (`!t r q. lh_rename q (lh_rename r t) = lh_rename (q o r) t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_RENAME; LH_RUP_COMPOSE; o_THM]);;

let LH_RENAME_MAP = prove
 (`!t p r. lh_map_levels p (lh_rename r t) = lh_rename r (lh_map_levels p t)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_MAP_LEVELS; LH_RENAME]);;

let LH_RENAME_PARAMS = prove
 (`!t r. lh_params (lh_rename r t) = lh_params t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_RENAME; LH_PARAMS]);;

let LH_RUP_USED = prove
 (`!b r i. (?j. lh_uses j b /\ lh_rup r j = SUC i) <=>
            ?j. lh_uses (SUC j) b /\ r j = i`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num` MP_TAC) THEN
    MP_TAC(SPEC `j:num` num_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `n:num` SUBST1_TAC)) THEN
    REWRITE_TAC[LH_RUP; SUC_INJ] THEN MESON_TAC[NOT_SUC];
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `SUC j` THEN ASM_REWRITE_TAC[LH_RUP]]);;

let LH_RENAME_USES = prove
 (`!t r i. lh_uses i (lh_rename r t) <=> ?j. lh_uses j t /\ r j = i`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_RENAME; LH_USES; LH_RUP_USED] THEN MESON_TAC[]);;

let LH_REN_OK = new_definition
 `lh_ren_ok n m r <=> !i. i < n ==> r i < m`;;

let LH_RUP_OK = prove
 (`!n m r. lh_ren_ok n m r ==> lh_ren_ok (SUC n) (SUC m) (lh_rup r)`,
  REWRITE_TAC[LH_REN_OK] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[LH_RUP; LT_SUC; LT_0]);;

let LH_RENAME_SCOPE = prove
 (`!t n m r. lh_scope n t /\ lh_ren_ok n m r ==> lh_scope m (lh_rename r t)`,
  REWRITE_TAC[LH_SCOPE_USES; LH_RENAME_USES; LH_REN_OK] THEN MESON_TAC[]);;

let LH_WEAKEN = new_definition
 `lh_weaken d = lh_rename (\i. d + i)`;;

let LH_WEAKEN_ZERO = prove
 (`!t. lh_weaken 0 t = t`,
  REWRITE_TAC[LH_WEAKEN; ADD_CLAUSES; GSYM I_DEF; LH_RENAME_ID]);;

let LH_WEAKEN_ONE = prove
 (`lh_weaken 1 = lh_rename SUC`,
  REWRITE_TAC[LH_WEAKEN] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN ARITH_TAC);;

let LH_WEAKEN_ADD = prove
 (`!t d e. lh_weaken e (lh_weaken d t) = lh_weaken (e+d) t`,
  REWRITE_TAC[LH_WEAKEN; LH_RENAME_COMPOSE; o_DEF; ADD_ASSOC]);;

let LH_WEAKEN_SCOPE = prove
 (`!t n d. lh_scope n t ==> lh_scope (d+n) (lh_weaken d t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_WEAKEN] THEN
  MATCH_MP_TAC LH_RENAME_SCOPE THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[LH_REN_OK; LT_ADD_LCANCEL]);;

let LH_WEAKEN_USES = prove
 (`!t d i. lh_uses i (lh_weaken d t) <=> ?j. lh_uses j t /\ d + j = i`,
  REWRITE_TAC[LH_WEAKEN; LH_RENAME_USES]);;
