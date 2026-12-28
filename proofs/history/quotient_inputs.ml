(* Strip exactly one written binder. Keep the substitution under the
   remaining binders, so its evaluation can use the original caller. *)
let LH_SUPPLIED_BIND = prove
 (`!k:num->A->bool w r d s us a b x xs t.
    lh_supplied k w r d (lh_sub s (lh_inst (lh_actuals us) (lh_pi_tm a b))) (CONS x xs) t <=>
    lh_eval k w r d x IN lh_el k (lh_eval k w (lh_from_list (MAP (lh_leval r) us))
        (lh_eval k w r d o s) a) /\
    lh_supplied k w r d (lh_sub (lh_push x s) (lh_inst (lh_actuals us) b)) xs t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_RESOLVE_LEVELS;GSYM LH_EVAL_INST;GSYM LH_EVAL_SUB] THEN
  REWRITE_TAC[LH_INST;LH_MAP_LEVELS;LH_SUB;LH_SUPPLIED;injectivity "lh_term";LH_SUPPLY_PLUG;
    GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2]);;

let LH_QUOT_AT = prove
 (`!k:num->A->bool i a r.
    oc_sizes k /\ a IN lh_class k i /\ r IN lh_el k (lh_reltype k a)
    ==> lh_app k (lh_app k (lh_quot_value k i) a) r = lh_quot k i a r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`] LH_QUOT_VALUE_FULL) THEN
  ASM_SIMP_TAC[LH_DELIVERS;LH_NEXT_ARG;LH_EL_POINTS] THEN
  DISCH_THEN(MP_TAC o SPEC `a:A` o last o CONJUNCTS) THEN ASM_SIMP_TAC[]);;

let LH_QUOTIENT_INPUTS = new_definition
 `lh_quotient_inputs (k:num->A->bool) (w:lh_symbol->B list->A) e op r <=>
    (~(op = lh_r_quot) ==> w (lh_global (lh_id_of e lh_r_quot) [r 0]) [] =
       lh_quot_value k (r 0)) /\
    (op = lh_r_qind ==> w (lh_global (lh_id_of e lh_r_mk) [r 0]) [] =
       lh_mk_value k (r 0)) /\
    (op = lh_r_qlift ==> !b x y. b IN lh_class k (r 1) /\ x IN lh_el k b /\ y IN lh_el k b ==>
       lh_app k (lh_app k (lh_app k (w (lh_global (lh_id_of e lh_r_identity) [r 1]) []) b) x) y =
       lh_prp k (x = y))`;;

let LH_RESPECT_EVALUATED = prove
 (`!k:num->A->bool w:lh_symbol->A list->A e r a b f d.
    oc_sizes k /\ lh_quotient_inputs k w e lh_r_qlift r /\ a IN lh_class k (r 0) /\
    b IN lh_class k (r 1) /\ f IN lh_el k (lh_arrow k a b)
    ==> lh_pi k a (\x. lh_pi k a (\y. lh_arrow k (lh_twice k d x y)
        (lh_app k (lh_app k (lh_app k (w (lh_global (lh_id_of e lh_r_identity) [r 1]) [])
             b) (lh_app k f x)) (lh_app k f y)))) = lh_respect_code k a d f`,
  REWRITE_TAC[LH_QUOTIENT_INPUTS; LH_RESPECT_CODE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_PI_CONG THEN REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_PI_CONG THEN REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LH_ARROW_OUT]);;

let LH_Q_METHOD_EVALUATED = prove
 (`!k:num->A->bool i a d b.
    oc_sizes k /\ a IN lh_class k i /\ d IN lh_el k (lh_reltype k a)
    ==> lh_pi k a (\x. lh_app k b
           (lh_app k (lh_app k (lh_app k (lh_mk_value k i) a) d) x)) =
        lh_ind_method k i a d b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_IND_METHOD] THEN
  MATCH_MP_TAC LH_PI_CONG THEN ASM_SIMP_TAC[REWRITE_RULE[LH_TWICE] LH_MK_AT]);;
