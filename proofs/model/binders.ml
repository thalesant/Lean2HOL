(* Section 3. The abstraction test sees only values. The product test
   sees only types. Neither operation receives an inferred level. *)
let LH_PRP = new_definition
 `lh_prp (k:num->A->bool) p = if p then lh_top k else lh_bot k`;;

let LH_TYPED = new_definition
 `lh_typed (k:num->A->bool) i j a b <=>
    a IN lh_class k i /\ (!x. x IN lh_el k a ==> b x IN lh_class k j)`;;

let LH_SECTION = new_definition
 `lh_section (k:num->A->bool) a b f <=>
    !x. x IN lh_el k a ==> f x IN lh_el k (b x)`;;

let LH_LAM = new_definition
 `lh_lam (k:num->A->bool) a f =
    if !x. x IN lh_el k a ==> f x = lh_star k then lh_star k
    else lh_fn k a (lh_graph k (lh_el k a) f)`;;

let LH_APP = new_definition
 `lh_app (k:num->A->bool) z x =
    if z = lh_star k then lh_star k
    else lh_get k (EL 1 (SND (lh_view k z))) x`;;

let LH_COLLAPSES = new_definition
 `lh_collapses (k:num->A->bool) a b <=>
    !x. x IN lh_el k a ==> b x IN lh_truths k`;;

let LH_PI = new_definition
 `lh_pi (k:num->A->bool) a b =
    if lh_collapses k a b
    then lh_prp k (!x. x IN lh_el k a ==> b x = lh_top k)
    else lh_raw k a (lh_el k a) b (lh_el k o b)`;;

let LH_APP_STAR = prove
 (`!k:num->A->bool x. lh_app k (lh_star k) x = lh_star k`,
  REWRITE_TAC[LH_APP]);;

let LH_FN_NOT_STAR = prove
 (`!k:num->A->bool a g.
     oc_sizes k /\ lh_valid k a /\ lh_valid k g ==> ~(lh_fn k a g = lh_star k)`,
  SIMP_TAC[LH_FN; LH_STAR; LH_TAG_EQ; ALL] THEN CONV_TAC NUM_REDUCE_CONV);;

let LH_APP_FN = prove
 (`!k:num->A->bool a g x.
     oc_sizes k /\ lh_valid k a /\ lh_valid k g
     ==> lh_app k (lh_fn k a g) x = lh_get k g x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_APP; LH_FN_NOT_STAR] THEN
  ASM_SIMP_TAC[LH_FN; LH_VIEW_TAG; ALL; num_CONV `1`; EL; TL; HD]);;

let LH_SECTIONS_CONG = prove
 (`!k:num->A->bool d e t.
     (!x. x IN d ==> e x = t x) ==> lh_sections k d e = lh_sections k d t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[EXTENSION; LH_IN_SECTIONS] THEN ASM_MESON_TAC[]);;

let LH_LAM_CONG = prove
 (`!k:num->A->bool a u f g.
     a = u /\ (!x. x IN lh_el k a ==> f x = g x) ==> lh_lam k a f = lh_lam k u g`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  SUBGOAL_THEN `lh_graph k (lh_el (k:num->A->bool) a) f = lh_graph k (lh_el k a) g`
  ASSUME_TAC THENL [MATCH_MP_TAC LH_GRAPH_CONG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(!x. x IN lh_el (k:num->A->bool) a ==> f x = lh_star k) <=>
               (!x. x IN lh_el k a ==> g x = lh_star k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ASM_REWRITE_TAC[LH_LAM]]);;

let LH_APP_CONG = prove
 (`!k:num->A->bool z w x y.
     z = w /\ x = y ==> lh_app k z x = lh_app k w y`,
  SIMP_TAC[]);;

let LH_PI_CONG = prove
 (`!k:num->A->bool a u b c.
     a = u /\ (!x. x IN lh_el k a ==> b x = c x) ==> lh_pi k a b = lh_pi k u c`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  SUBGOAL_THEN `lh_sections k (lh_el (k:num->A->bool) a) (lh_el k o b) =
                lh_sections k (lh_el k a) (lh_el k o c)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_SECTIONS_CONG THEN ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_graph k (lh_el (k:num->A->bool) a) b = lh_graph k (lh_el k a) c`
  ASSUME_TAC THENL [MATCH_MP_TAC LH_GRAPH_CONG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_PI; LH_RAW; LH_FUNCTIONS; LH_COLLAPSES] THEN
  SUBGOAL_THEN `(!x. x IN lh_el (k:num->A->bool) a ==> b x IN lh_truths k) <=>
               (!x. x IN lh_el k a ==> c x IN lh_truths k)` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(!x. x IN lh_el (k:num->A->bool) a ==> b x = lh_top k) <=>
               (!x. x IN lh_el k a ==> c x = lh_top k)` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; REFL_TAC]);;

let LH_TYPED_READY = prove
 (`!k:num->A->bool i j a b h.
     oc_sizes k /\ lh_typed k i j a b /\ 0 < h /\ i <= h /\ j <= h
     ==> lh_ready k h a (lh_el k a) b (lh_el k o b)`,
  REWRITE_TAC[LH_READY; LH_TYPED; o_THM] THEN MESON_TAC[LH_SIZE]);;

let LH_TYPED_BOUND = prove
 (`!k:num->A->bool i j a b.
     oc_sizes k /\ lh_typed k i j a b
     ==> lh_ready k (SUC (MAX i j)) a (lh_el k a) b (lh_el k o b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_TYPED_READY THEN
  MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let LH_NONPROP_POS = prove
 (`!k:num->A->bool i j a b.
     lh_typed k i j a b /\ ~lh_collapses k a b ==> 0 < j`,
  REWRITE_TAC[LH_TYPED; LH_COLLAPSES] THEN
  MESON_TAC[LH_CLASS_ZERO; ARITH_RULE `j = 0 \/ 0 < j`]);;

let LH_PI_RAW_FORM = prove
 (`!k:num->A->bool i j a b.
     oc_sizes k /\ lh_typed k i j a b /\ ~lh_collapses k a b
     ==> lh_pi k a b IN lh_class k (MAX i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < j` ASSUME_TAC THENL [ASM_MESON_TAC[LH_NONPROP_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < MAX i j /\ i <= MAX i j /\ j <= MAX i j` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_CLASS_RULE] THEN REPEAT DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`i:num`; `j:num`; `a:A`; `lh_el (k:num->A->bool) a`;
                        `b:A->A`; `lh_el (k:num->A->bool) o (b:A->A)`] THEN
  ASM_REWRITE_TAC[LH_PI; o_THM; GSYM LH_COLLAPSES] THEN
  ASM_MESON_TAC[LH_TYPED_READY; LH_TYPED]);;

let LH_PI_FORM = prove
 (`!k:num->A->bool i j a b.
     oc_sizes k /\ lh_typed k i j a b
     ==> lh_pi k a b IN lh_class k (lh_imax i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `lh_collapses (k:num->A->bool) a b` THENL
   [ASM_REWRITE_TAC[LH_PI; LH_IMAX; LH_PRP] THEN
    ASM_CASES_TAC `j = 0` THENL
     [ASM_REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS] THEN COND_CASES_TAC THEN
      REWRITE_TAC[IN_INSERT];
      SUBGOAL_THEN `0 < j` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `!x. x IN lh_el (k:num->A->bool) a ==> b x = lh_top k` ASSUME_TAC THENL
       [ASM_MESON_TAC[LH_TRUTH_POS; LH_TYPED; LH_COLLAPSES];
        ASM_REWRITE_TAC[LH_TOP_CLASS]]];
    SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_NONPROP_POS; LT_REFL];
      ASM_REWRITE_TAC[LH_IMAX] THEN ASM_MESON_TAC[LH_PI_RAW_FORM]]]);;
