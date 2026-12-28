(* A projection is independent of the level instance and parameters. *)
let LH_SELECT_FIELD = new_definition
 `lh_select_field (k:num->A->bool) i z =
    if FST (lh_view k z) = 7
    then EL i (lh_untuple k (HD (TL (SND (lh_view k z)))))
    else lh_star k`;;

let LH_PROJECT_NODE = prove
 (`!k:num->A->bool l ys i. oc_sizes k /\ lh_valid k l /\ ALL (lh_valid k) ys
    ==> lh_select_field k i (lh_node k l ys) = EL i ys`,
  SIMP_TAC[LH_SELECT_FIELD; LH_NODE; LH_VIEW_TAG; LH_TUPLE_VALID; ALL; TL; HD; LH_UNTUPLE_TUPLE]);;

let LH_PROJECT_STAR = prove
 (`!k:num->A->bool i. oc_sizes k ==> lh_select_field k i (lh_star k) = lh_star k`,
  SIMP_TAC[LH_SELECT_FIELD; LH_STAR; LH_VIEW_TAG; ALL; ARITH]);;

let LH_TELESCOPE_VALUES = new_recursive_definition list_RECURSION
 `(!k:num->A->bool w r d t. lh_telescope_values k w r d t [] <=>
      ?f us xs. t = lh_call f us xs) /\
  (!k w r d t y ys. lh_telescope_values k w r d t (CONS y ys) <=>
      ?a b. t = lh_pi_tm a b /\ y IN lh_el k (lh_eval k w r d a) /\
            lh_telescope_values k w r (lh_push y d) b ys)`;;

let LH_CALL_NOT_PI = prove
 (`!xs f us a b. ~(lh_call f us xs = lh_pi_tm a b)`,
  SUBGOAL_THEN `!xs t a b. ~(t = lh_pi_tm a b) ==> ~(lh_apps t xs = lh_pi_tm a b)`
    (fun th -> SIMP_TAC[LH_CALL; th; LH_TERM_DISTINCT]) THEN
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[LH_APPS; LH_TERM_DISTINCT]);;

let LH_TELESCOPE_STEP = prove
 (`!k:num->A->bool w r d a b ys.
     lh_telescope_values k w r d (lh_pi_tm a b) ys ==>
     ?x xs. ys = CONS x xs /\ x IN lh_el k (lh_eval k w r d a) /\
            lh_telescope_values k w r (lh_push x d) b xs`,
  REPEAT GEN_TAC THEN SPEC_TAC(`ys:A list`,`ys:A list`) THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_TELESCOPE_VALUES; LH_TERM_INJ] THEN MESON_TAC[LH_CALL_NOT_PI]);;

let LH_TELESCOPE_SUB = prove
 (`!ys k:num->A->bool w r d t s.
    lh_telescope_values k w r (lh_eval k w r d o s) t ys
    ==> lh_telescope_values k w r d (lh_sub s t) ys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_TELESCOPE_VALUES] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[LH_CALL; LH_APPS_SUB; LH_SUB] THEN MESON_TAC[];
    MAP_EVERY EXISTS_TAC [`lh_sub s a`;`lh_sub (lh_lift s) b`] THEN
    ASM_REWRITE_TAC[LH_SUB; LH_EVAL_SUB] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LH_EVAL_LIFT]]);;

let LH_TELESCOPE_FREE = prove
 (`!ys k:num->A->bool w r d u t.
    lh_telescope_values k w r d t ys /\ (!i. lh_uses i t ==> d i = u i)
    ==> lh_telescope_values k w r u t ys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_TELESCOPE_VALUES] THENL [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:lh_term` (X_CHOOSE_THEN `b:lh_term` STRIP_ASSUME_TAC)) MP_TAC) THEN
  ASM_REWRITE_TAC[LH_USES] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:lh_term`;`b:lh_term`] THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d a = lh_eval k w r u a`
      (fun th -> ASM_REWRITE_TAC[GSYM th]) THEN MATCH_MP_TAC LH_EVAL_FREE THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `lh_push h (d:num->A)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_PUSH_AGREE THEN ASM_MESON_TAC[]]);;

let LH_TELESCOPE_ADVANCE = prove
 (`!k:num->A->bool w r d b ys y t.
    lh_telescope_values k w r (lh_push y d) b ys /\
    (y = lh_eval k w r d t \/ ~lh_uses 0 b)
    ==> lh_telescope_values k w r d (lh_plug t b) ys`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[LH_PLUG] THEN MATCH_MP_TAC LH_TELESCOPE_SUB THEN
  MATCH_MP_TAC LH_TELESCOPE_FREE THEN EXISTS_TAC `lh_push y (d:num->A)` THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [LH_FORALL_INDEX] THEN
  REWRITE_TAC[LH_PUSH; o_THM; LH_EVAL] THEN ASM_MESON_TAC[]);;

let LH_PROOF_IS_STAR = prove
 (`!k:num->A->bool a y.
     oc_sizes k /\ a IN lh_class k 0 /\ y IN lh_el k a ==> y = lh_star k`,
  REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_EL_POINTS; IN_SING; NOT_IN_EMPTY]);;

let LH_PROJECTS = new_definition
 `lh_projects (k:num->A->bool) w f z i ys <=>
    !n. n < LENGTH ys ==> w (lh_projection f (i+n)) [z] = lh_select_field k (i+n) z /\
                          (~(z = lh_star k) ==> lh_select_field k (i+n) z = EL n ys)`;;

let LH_PROJECTS_CONS = prove
 (`!k:num->A->bool w f z i y ys.
    lh_projects k w f z i (CONS y ys) ==>
    w (lh_projection f i) [z] = lh_select_field k i z /\
    (~(z = lh_star k) ==> lh_select_field k i z = y) /\ lh_projects k w f z (SUC i) ys`,
  REWRITE_TAC[LH_PROJECTS] THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [LH_FORALL_INDEX] THEN
  REWRITE_TAC[LENGTH; LT_0; LT_SUC; ADD_CLAUSES; EL; HD; TL] THEN MESON_TAC[]);;

let LH_RESIDUAL = new_definition
 `lh_residual (k:num->A->bool) w r g f x h i t <=>
    !d. lh_fits k w r g d ==>
      (lh_eval k w r d x = lh_star k ==> lh_leval r h = 0) /\
      ?ys. lh_telescope_values k w r d t ys /\
           lh_projects k w f (lh_eval k w r d x) i ys`;;

let LH_RESIDUAL_STEP = prove
 (`!k:num->A->bool w r g f x h i a b d.
    oc_sizes k /\ lh_residual k w r g f x h i (lh_pi_tm a b) /\ lh_fits k w r g d
    ==> (lh_eval k w r d x = lh_star k ==> lh_leval r h = 0) /\
        ?y ys. y IN lh_el k (lh_eval k w r d a) /\
          lh_telescope_values k w r (lh_push y d) b ys /\
          lh_projects k w f (lh_eval k w r d x) (SUC i) ys /\
          (lh_eval k w r d (lh_proj_tm f i x) = y \/
           lh_leval r h = 0 /\ lh_eval k w r d (lh_proj_tm f i x) = lh_star k)`,
  REWRITE_TAC[LH_RESIDUAL; LH_EVAL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (MP_TAC o SPEC `d:num->A`) ASSUME_TAC)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ys:A list`
    (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP LH_TELESCOPE_STEP) ASSUME_TAC))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`x':A`;`xs:A list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_PROJECTS_CONS; LH_PROJECT_STAR]);;

let LH_RESIDUAL_NEXT = prove
 (`!k:num->A->bool w r g f x h i a b.
    oc_sizes k /\ lh_residual k w r g f x h i (lh_pi_tm a b) /\
    (~lh_uses 0 b \/ (!d. lh_fits k w r g d /\ lh_leval r h = 0
                    ==> lh_eval k w r d a IN lh_class k 0))
    ==> lh_residual k w r g f x h (SUC i) (lh_plug (lh_proj_tm f i x) b)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) THEN
  REWRITE_TAC[LH_RESIDUAL] THEN X_GEN_TAC `d:num->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `g:lh_entry list`;`f:num`;`x:lh_term`;`h:lh_level`;`i:num`;`a:lh_term`;`b:lh_term`;
    `d:num->A`] LH_RESIDUAL_STEP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:A` (X_CHOOSE_THEN `ys:A list`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)))))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `ys:A list` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LH_TELESCOPE_ADVANCE THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[LH_PROOF_IS_STAR]);;

let LH_LEGAL_ZERO = prove
 (`!k:num->A->bool w r cap p q g f x h i a.
    oc_sizes k /\ lh_premises k w r q p /\ lh_legal r cap p g f x h i a
    ==> !d. lh_fits k w r g d /\ lh_leval r h = 0 ==> lh_eval k w r d a IN lh_class k 0`,
  REWRITE_TAC[LH_LEGAL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?u. lh_leval r u = 0 /\ lh_holds (k:num->A->bool) w r g a a (lh_sort_tm u)`
    (CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THENL
   [ASM_MESON_TAC[LH_PREM_HAS]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_HOLDS; LH_SAT; LH_EVAL; LH_EL_POINTS] THEN ASM_MESON_TAC[]);;

let LH_LEGAL_RESIDUAL = prove
 (`!k:num->A->bool w r cap p g f x h i a.
    oc_sizes k /\ lh_premises k w r (lh_residual k w r) p /\ lh_legal r cap p g f x h i a
    ==> !d. lh_fits k w r g d ==>
       (lh_eval k w r d x = lh_star k ==> lh_eval k w r d a IN lh_class k 0) /\
       lh_eval k w r d (lh_proj_tm f i x) IN lh_el k (lh_eval k w r d a)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP LH_LEGAL_ZERO th) THEN STRIP_ASSUME_TAC(REWRITE_RULE[LH_LEGAL] th)) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_residual (k:num->A->bool) w r g f x h i (lh_pi_tm a b)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PREMISES; LH_MEANING]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_leval r h = 0 ==> lh_eval (k:num->A->bool) w r d a IN lh_class k 0`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `g:lh_entry list`;`f:num`;`x:lh_term`;`h:lh_level`;`i:num`;`a:lh_term`;`b:lh_term`;
    `d:num->A`] LH_RESIDUAL_STEP) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_PROOF_IS_STAR]);;

(* A constructor prefix records its syntactic residual, without any
   derivability or field judgments. Arguments may use later symbols. *)
let LH_SUPPLIED = new_recursive_definition list_RECURSION
 `(!k:num->A->bool w r d a t. lh_supplied k w r d a [] t <=> a = t) /\
  (!k w r d a x xs t. lh_supplied k w r d a (CONS x xs) t <=>
     ?b c. a = lh_pi_tm b c /\ lh_eval k w r d x IN lh_el k (lh_eval k w r d b) /\
           lh_supplied k w r d (lh_plug x c) xs t)`;;

let LH_SUPPLIED_PREFIX = new_definition
 `lh_supplied_prefix (k:num->A->bool) w e m r cap d f us xs t <=>
    ?a. lh_decl e m r cap f us a /\ lh_supplied k w r d a xs t`;;

let LH_SPINE_VALUES = prove
 (`!xs k:num->A->bool w r cap p q g d f a t.
    lh_premises k w r q p /\ lh_fits k w r g d /\ lh_spine r cap p g f a xs t
    ==> lh_supplied k w r d a xs t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_SPINE; LH_SUPPLIED] THENL [MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`d':lh_term`;`t'':lh_term`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_PREM_HAS; LH_AT_VALUE]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

let LH_PREFIX_VALUES = prove
 (`!k:num->A->bool w e m r cap p q g d f us xs t.
    lh_premises k w r q p /\ lh_fits k w r g d /\ lh_prefix e m r cap p g f us xs t
    ==> lh_supplied_prefix k w e m r cap d f us xs t`,
  REWRITE_TAC[LH_PREFIX; LH_SUPPLIED_PREFIX] THEN MESON_TAC[LH_SPINE_VALUES]);;

let LH_RECORD_CASES = new_definition
 `lh_record_cases (k:num->A->bool) w e m r cap <=>
    !d f us a c ps js t out z.
      lh_single e m r cap f us a c /\ LENGTH ps = LENGTH (lh_pars a) /\
      LENGTH js = LENGTH (lh_indices a) /\
      lh_supplied_prefix k w e m r cap d (lh_cname c) us ps t /\
      lh_supplied_prefix k w e m r cap d f us (APPEND ps js) out /\
      z IN lh_el k (lh_eval k w r d (lh_call f us (APPEND ps js)))
      ==> ?ys. lh_telescope_values k w r d t ys /\
           ((z = lh_star k /\ lh_leval r (lh_lsub (lh_actuals us) (lh_height a)) = 0) \/
            (?l. lh_valid k l /\ ALL (lh_valid k) ys /\ z = lh_node k l ys))`;;

let LH_PROJECTION_TABLE = new_definition
 `lh_projection_table (k:num->A->bool) w e m r cap <=>
    !f us a c. lh_single e m r cap f us a c ==>
      !i z. w (lh_projection f i) [z] = lh_select_field k i z`;;

let LH_NODE_NOT_STAR = prove
 (`!k:num->A->bool l ys. oc_sizes k /\ lh_valid k l /\ ALL (lh_valid k) ys
    ==> ~(lh_node k l ys = lh_star k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `lh_view (k:num->A->bool)`) THEN
  ASM_SIMP_TAC[LH_NODE; LH_STAR; LH_VIEW_TAG; LH_TUPLE_VALID; ALL; PAIR_EQ; ARITH]);;

let LH_START_FIELDS = prove
 (`!k:num->A->bool w e m r cap d f us a c ps js t out z.
    oc_sizes k /\ lh_record_cases k w e m r cap /\ lh_projection_table k w e m r cap /\
    lh_single e m r cap f us a c /\ LENGTH ps = LENGTH (lh_pars a) /\
    LENGTH js = LENGTH (lh_indices a) /\
    lh_supplied_prefix k w e m r cap d (lh_cname c) us ps t /\
    lh_supplied_prefix k w e m r cap d f us (APPEND ps js) out /\
    z IN lh_el k (lh_eval k w r d (lh_call f us (APPEND ps js)))
    ==> (z = lh_star k ==> lh_leval r (lh_lsub (lh_actuals us) (lh_height a)) = 0) /\
        ?ys. lh_telescope_values k w r d t ys /\ lh_projects k w f z 0 ys`,
  REWRITE_TAC[LH_RECORD_CASES; LH_PROJECTION_TABLE; LH_PROJECTS; ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d:num->A`;`f:num`;`us:lh_level list`;`a:lh_family`;
      `c:lh_ctor`;`ps:lh_term list`;`js:lh_term list`;`t:lh_term`;`out:lh_term`;`z:A`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_MESON_TAC[LH_NODE_NOT_STAR; LH_PROJECT_NODE]);;

let LH_FIELD_MOVE = prove
 (`!k:num->A->bool w r cap p g f x h i a b.
    oc_sizes k /\ lh_premises k w r (lh_residual k w r) p /\
    p (lh_field g f x h i (lh_pi_tm a b)) /\
    (~lh_uses 0 b \/ lh_legal r cap p g f x h i a)
    ==> lh_residual k w r g f x h (SUC i) (lh_plug (lh_proj_tm f i x) b)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC))) THEN
  MATCH_MP_TAC LH_RESIDUAL_NEXT THEN EXISTS_TAC `a:lh_term` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_PREMISES; LH_MEANING];
    FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[LH_LEGAL_ZERO]]);;

let LH_PUBLIC_FIELDS = prove
 (`!k:num->A->bool w e m r cap.
    oc_sizes k /\ lh_record_cases k w e m r cap /\ lh_projection_table k w e m r cap
    ==> lh_field_contract k w e m r cap (lh_residual k w r)`,
  REWRITE_TAC[LH_FIELD_CONTRACT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_TRAVERSE] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
     [FIRST_X_ASSUM STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[LH_RESIDUAL] THEN
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_START_FIELDS THEN
      MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`c:lh_ctor`;
        `ps:lh_term list`;`js:lh_term list`;`out:lh_term`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[LH_PREFIX_VALUES]; ASM_MESON_TAC[LH_PREFIX_VALUES];
        ASM_MESON_TAC[LH_AT_VALUE; LH_PREM_HAS]];
      FIRST_X_ASSUM STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`cap:num`;
          `p:lh_goal->bool`;`g:lh_entry list`;`f:num`;`x:lh_term`;`h:lh_level`;`j:num`;
          `a:lh_term`;`b:lh_term`] LH_FIELD_MOVE) THEN ASM_SIMP_TAC[LH_PLUG_UNUSED];
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_FIELD_MOVE THEN
        MAP_EVERY EXISTS_TAC [`cap:num`;`p:lh_goal->bool`;`a:lh_term`] THEN ASM_REWRITE_TAC[]]];
    REWRITE_TAC[LH_HOLDS; LH_SAT] THEN ASM_MESON_TAC[LH_LEGAL_RESIDUAL]]);;
