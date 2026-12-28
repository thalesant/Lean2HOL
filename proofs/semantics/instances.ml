(* Syntactic substitutions carry each required local equation as
   well as a typed component. Local lookup handles intervening binders. *)
let LH_LEGAL_SUB = new_definition
 `lh_legal_sub p g s h <=>
    (!i a. lh_local h i (lh_assume a) ==> lh_has p g (s i) (lh_sub s a)) /\
    (!i a v. lh_local h i (lh_define a v) ==>
              p (lh_eq g (s i) (lh_sub s v) (lh_sub s a)))`;;

let LH_LEGAL_SUB_FITS = prove
 (`!k:num->A->bool w e m r cap g s h d.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    lh_legal_sub (lh_derives e m r cap) g s h
    ==> lh_sub_fits k w r d s h`,
  REWRITE_TAC[LH_LEGAL_SUB; LH_HAS; LH_SUB_FITS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN MATCH_MP_TAC LH_ENTRY_INDUCT THEN
  REWRITE_TAC[LH_EMAP; LH_ENTRY_SAT] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[REWRITE_RULE[LH_HOLDS; LH_SAT] LH_RELATIVE]);;

(* Small introductions used below. Explicit supports exercise the
   actual least judgments rather than a separate example calculus. *)
let LH_ADD_ASSUMPTION = prove
 (`!e m r cap g a u. lh_leval r u <= cap /\
    lh_derives e m r cap (lh_eq g a a (lh_sort_tm u))
    ==> lh_derives e m r cap (lh_ctx (lh_ext g a))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LH_EQ_SUPPORT) THEN
  STRIP_TAC THEN MATCH_MP_TAC LH_INTRO THEN
  EXISTS_TAC `[lh_ctx g;lh_eq g a a (lh_sort_tm u)]` THEN
  ASM_REWRITE_TAC[ALL; LH_RULE] THEN DISJ1_TAC THEN
  REWRITE_TAC[LH_CONTEXT_RULE] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`g:lh_entry list`;`a:lh_term`] THEN
  REWRITE_TAC[LH_FORM; LH_TYPE_EQ; MEM] THEN
  EXISTS_TAC `u:lh_level` THEN ASM_REWRITE_TAC[]);;

let LH_ADD_DEFINITION = prove
 (`!e m r cap g a v u. lh_leval r u <= cap /\
    lh_derives e m r cap (lh_eq g a a (lh_sort_tm u)) /\
    lh_derives e m r cap (lh_eq g v v a)
    ==> lh_derives e m r cap (lh_ctx (APPEND g [lh_define a v]))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LH_EQ_SUPPORT) THEN
  STRIP_TAC THEN MATCH_MP_TAC LH_INTRO THEN
  EXISTS_TAC `[lh_ctx g;lh_eq g a a (lh_sort_tm u);lh_eq g v v a]` THEN
  ASM_REWRITE_TAC[ALL; LH_RULE] THEN DISJ1_TAC THEN
  REWRITE_TAC[LH_CONTEXT_RULE] THEN DISJ2_TAC THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`g:lh_entry list`;`a:lh_term`;`v:lh_term`] THEN
  REWRITE_TAC[LH_FORM; LH_TYPE_EQ; LH_HAS; MEM] THEN
  EXISTS_TAC `u:lh_level` THEN ASM_REWRITE_TAC[]);;

let LH_CHANGE_TYPE = prove
 (`!e m r cap g x y a b u.
    lh_derives e m r cap (lh_eq g x y a) /\ lh_leval r u <= cap /\
    lh_derives e m r cap (lh_eq g a b (lh_sort_tm u))
    ==> lh_derives e m r cap (lh_eq g x y b)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ALL] (MATCH_MP LH_EQ_SUPPORT (CONJUNCT1 th))) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ALL] (MATCH_MP LH_EQ_SUPPORT (CONJUNCT2(CONJUNCT2 th))))) THEN
  MATCH_MP_TAC LH_EQ_INTRO THEN
  EXISTS_TAC `[lh_ctx g;lh_eq g x y a;lh_eq g a b (lh_sort_tm u)]` THEN
  ASM_REWRITE_TAC[ALL; MEM; LH_EQUATION] THEN DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN
  REPLICATE_TAC 7 DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `a:lh_term` THEN
  REWRITE_TAC[MEM; LH_TYPE_EQ] THEN EXISTS_TAC `u:lh_level` THEN ASM_REWRITE_TAC[]);;

let LH_PROP_IN_CTX = prove
 (`!e r g. lh_derives e 0 r 1 (lh_ctx g)
    ==> lh_derives e 0 r 1 (lh_eq g (lh_sort_tm lh_zero) (lh_sort_tm lh_zero)
                                    (lh_sort_tm (lh_succ lh_zero)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx g]` THEN
  ASM_REWRITE_TAC[ALL; MEM; LH_SCOPED; LH_SCOPE; LH_USCOPE; LH_PARAMS;
                  LH_LVARS; NOT_IN_EMPTY; LH_EQUATION] THEN
  DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`lh_zero`;`lh_zero`] THEN
  REWRITE_TAC[LH_SORT_GUARD; LH_LEQUIV; LH_LEVAL; ARITH]);;

let LH_PROP_CONST = prove
 (`!e r c. MEM (lh_sig c 0 (lh_sort_tm lh_zero)) e /\ MEM (lh_checked c []) e
    ==> lh_derives e 0 r 1
          (lh_eq [] (lh_const_tm c []) (lh_const_tm c []) (lh_sort_tm lh_zero))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx []]` THEN
  REWRITE_TAC[ALL; MEM; LH_SCOPED; LH_SCOPE; LH_USCOPE; LH_PARAMS; LH_EMPTY_CTX;
              LH_COLLECT_CLAUSES; LH_LVARS; NOT_IN_EMPTY; LH_EQUATION] THEN
  DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN REPLICATE_TAC 2 DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`c:num`;`[]:lh_level list`;`[]:lh_level list`] THEN
  ASM_REWRITE_TAC[LH_DECL; LH_INSTANCE_OK; MAP; ALL2] THEN
  SUBGOAL_THEN
   `MEM (lh_sig c 0 (lh_sort_tm lh_zero)) e /\ lh_arguments 0 0 r 1 [] /\
    lh_sort_tm lh_zero = lh_inst (lh_actuals []) (lh_sort_tm lh_zero)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[LH_ARGUMENTS; ALL; LENGTH; LH_INST; LH_MAP_LEVELS; LH_LSUB];
    MESON_TAC[]]);;

let LH_CHECKED_LAW_USE = prove
 (`!k:num->A->bool w e m r cap g s h d x y a.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    lh_legal_sub (lh_derives e m r cap) g s h /\
    lh_meets k w r (lh_law_req h x y a)
    ==> lh_sat k w r d (lh_sub s x) (lh_sub s y) (lh_sub s a)`,
  MESON_TAC[LH_LEGAL_SUB_FITS; LH_LAW_USE]);;

let LH_CHECKED_OPERATION_USE = prove
 (`!k:num->A->bool w e m r cap g s h d z is a.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    lh_legal_sub (lh_derives e m r cap) g s h /\
    lh_meets k w r (lh_op_req z h is a)
    ==> w z (MAP (lh_eval k w r d) (MAP s is)) IN lh_el k (lh_eval k w r d (lh_sub s a))`,
  MESON_TAC[LH_LEGAL_SUB_FITS; LH_OPERATION_USE]);;
