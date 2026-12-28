(* The actual and template tests have different environments. The
   conversion below uses only the actual one, even in the sort rule. *)
let LH_BOUNDED_PROP = prove
 (`!e m r cap g a u. 0 < cap /\ lh_lequiv u lh_zero /\
    lh_has (lh_derives e m r cap) g a (lh_sort_tm u)
    ==> lh_has (lh_derives e m r cap) g a (lh_sort_tm lh_zero)`,
  REWRITE_TAC[LH_HAS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o MATCH_MP LH_EQ_SUPPORT) THEN
  SUBGOAL_THEN `lh_leval r u = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LEQUIV;LH_LEVAL];ALL_TAC] THEN
  SUBGOAL_THEN `lh_derives e m r cap (lh_eq g (lh_sort_tm u) (lh_sort_tm lh_zero)
                  (lh_sort_tm (lh_succ u)))` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx g]` THEN
    ASM_REWRITE_TAC[ALL;MEM;LH_EQUATION] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_SCOPED;LH_USCOPE;LH_PARAMS]) THEN
    ASM_REWRITE_TAC[LH_SCOPED;LH_SCOPE;LH_USCOPE;LH_PARAMS;LH_LVARS;NOT_IN_EMPTY] THEN
    DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN DISJ2_TAC THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`u:lh_level`;`lh_zero`] THEN ASM_REWRITE_TAC[LH_SORT_GUARD];ALL_TAC] THEN
  MATCH_MP_TAC LH_EQ_INTRO THEN
  EXISTS_TAC `[lh_ctx g;lh_eq g a a (lh_sort_tm u);
       lh_eq g (lh_sort_tm u) (lh_sort_tm lh_zero) (lh_sort_tm (lh_succ u))]` THEN
  ASM_REWRITE_TAC[ALL;MEM;LH_EQUATION;LH_SCOPED;LH_SCOPE;LH_USCOPE;LH_PARAMS;LH_LVARS;NOT_IN_EMPTY] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_SCOPED;LH_USCOPE;LH_PARAMS]) THEN ASM_REWRITE_TAC[] THEN
  DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN REPLICATE_TAC 7 DISJ2_TAC THEN DISJ1_TAC THEN
  EXISTS_TAC `lh_sort_tm u` THEN REWRITE_TAC[LH_TYPE_EQ;MEM] THEN
  EXISTS_TAC `lh_succ u` THEN ASM_REWRITE_TAC[LH_LEVAL;LE_SUC_LT]);;

let LH_BOUNDED_PROOF_FIELD = prove
 (`!e m r cap g a u.
    0 < cap /\ lh_lequiv u lh_zero /\ lh_has (lh_derives e m r cap) g a (lh_sort_tm u) /\
    (!s. ?b. !n. b <= n ==> lh_has (lh_derives (CONS lh_templates e) m s n) g a (lh_sort_tm lh_zero))
    ==> lh_proof_field e m r cap g a`,
  REWRITE_TAC[LH_PROOF_FIELD] THEN MESON_TAC[LH_BOUNDED_PROP]);;

let LH_ACTUAL_PROPOSITION = prove
 (`!k:num->A->bool w e m r cap g a u d.
    oc_sizes k /\ lh_live k e w /\ lh_fits k w r g d /\
    lh_has (lh_derives e m r cap) g a (lh_sort_tm u) /\ lh_leval r u = 0
    ==> lh_eval k w r d a IN lh_class k 0 /\
        (!x. x IN lh_el k (lh_eval k w r d a) ==> x = lh_star k)`,
  REWRITE_TAC[LH_LIVE;LH_HAS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`g:lh_entry list`;`a:lh_term`;`a:lh_term`;`lh_sort_tm u`] LH_RELATIVE) THEN
  ASM_SIMP_TAC[LH_HOLDS;LH_SAT;LH_EVAL;LH_EL_POINTS] THEN ASM_MESON_TAC[LH_PROOF_IS_STAR]);;

let LH_SINGLETON_SEMANTIC_TEST = prove
 (`!k:num->A->bool w e m r cap g a u h d.
    oc_sizes k /\ lh_live k e w /\ lh_fits k w r g d /\ lh_leval r h = 0 /\
    lh_has (lh_derives e m r cap) g a (lh_sort_tm u) /\
    (lh_leval r u = 0 \/ lh_lle u h \/
     ?b. lh_has (lh_derives e m r b) g a (lh_sort_tm lh_zero))
    ==> lh_eval k w r d a IN lh_class k 0 /\
        (!x. x IN lh_el k (lh_eval k w r d a) ==> x = lh_star k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_ACTUAL_PROPOSITION THENL
   [MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;`u:lh_level`];
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;`u:lh_level`];
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`b:num`;`g:lh_entry list`;`lh_zero`]] THEN
  ASM_REWRITE_TAC[LH_LEVAL] THEN ASM_MESON_TAC[LH_LLE;LE]);;
