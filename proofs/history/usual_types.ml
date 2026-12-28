(* Closed source telescopes. In the last codomain the stack from
   index zero is the proof of r x y, y, x, r, A. *)
let LH_PROPEXT_TYPE = new_definition
 `lh_propext_type iff_id eq_id =
    lh_pi_tm (lh_sort_tm lh_zero)
      (lh_pi_tm (lh_sort_tm lh_zero)
        (lh_pi_tm (lh_call iff_id [] [lh_var 1;lh_var 0])
          (lh_call eq_id [lh_succ lh_zero] [lh_sort_tm lh_zero;lh_var 2;lh_var 1])))`;;

let LH_CHOICE_TYPE = new_definition
 `lh_choice_type ne =
    lh_pi_tm (lh_sort_tm (lh_param 0))
      (lh_pi_tm (lh_call ne [lh_param 0] [lh_var 0]) (lh_var 1))`;;

let LH_QUOT_SOUND_TYPE = new_definition
 `lh_quot_sound_type qt mk eq_id =
    let u = lh_param 0 in
    let q = lh_call qt [u] [lh_var 4;lh_var 3] in
    let image = \j. lh_call mk [u] [lh_var 4;lh_var 3;lh_var j] in
    lh_pi_tm (lh_sort_tm u)
      (lh_pi_tm (lh_pi_tm (lh_var 0) (lh_pi_tm (lh_var 1) (lh_sort_tm lh_zero)))
        (lh_pi_tm (lh_var 1)
          (lh_pi_tm (lh_var 2)
            (lh_pi_tm (lh_apply (lh_apply (lh_var 2) (lh_var 1)) (lh_var 0))
              (lh_call eq_id [u] [q;image 2;image 1])))))`;;

let LH_CHOICE_POSTULATE_AT = prove
 (`!k:num->A->bool w e c d i u.
    oc_sizes k /\ lh_ctor_data k w e /\
    lh_listed e (lh_nonempty_family c d) /\ MEM (lh_checked d [i]) e
    ==> lh_choice k i (\a. lh_app k (w (lh_global c [i]) []) a)
        IN lh_el k (lh_eval k w (lh_from_list [i]) u (lh_choice_type c))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun p ->
    MP_TAC(MATCH_MP LH_CHOICE_FULL (CONJ (CONJUNCT1 p)
      (MATCH_MP LH_NONEMPTY_PREFIX (CONJUNCT2 p))))) THEN
  REWRITE_TAC[LH_DELIVERS;LH_CHOICE_TYPE;LH_CALL;LH_APPS;LH_EVAL;LH_PUSH;num_CONV `1`;
    LH_LEVAL;MAP;LH_FROM_LIST;LENGTH;LT;EL;HD] THEN MESON_TAC[]);;

let LH_PROPEXT_AT = prove
 (`!k:num->A->bool w e c d eq_id refl u.
    oc_sizes k /\ lh_ctor_data k w e /\
    lh_listed e (lh_iff_family c d) /\ MEM (lh_checked d []) e /\
    lh_listed e (lh_identity_family eq_id refl) /\ MEM (lh_checked refl [SUC 0]) e
    ==> lh_propext k (\p q. lh_app k (lh_app k (w (lh_global c []) []) p) q)
        IN lh_el k (lh_eval k w (lh_from_list []) u (lh_propext_type c eq_id))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun p -> STRIP_ASSUME_TAC p THEN
    let fs = CONJUNCTS p in
    MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[LH_DELIVERS] (MATCH_MP LH_PROPEXT_FULL
      (CONJ (hd fs) (MATCH_MP LH_IFF_PREFIX (end_itlist CONJ [el 1 fs;el 2 fs;el 3 fs])))))))) THEN
  REWRITE_TAC[LH_PROPEXT_TYPE;LH_CALL;LH_APPS;LH_EVAL;LH_PUSH;num_CONV `2`;num_CONV `1`;
              LH_LEVAL;MAP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC LH_PI_CONG THEN ASM_SIMP_TAC[LH_EL_POINTS] THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_PI_CONG THEN ASM_SIMP_TAC[LH_EL_POINTS] THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_PI_CONG THEN REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF;LH_RUN_ARGS] LH_IDENTITY_FIBRE) THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`refl:num`] THEN ASM_SIMP_TAC[LH_SORT_CLASS;LH_EL_POINTS]);;

let LH_QUOT_SOUND_AT = prove
 (`!k:num->A->bool w e qt mk eq_id refl i u.
    oc_sizes k /\ lh_ctor_data k w e /\
    lh_listed e (lh_identity_family eq_id refl) /\ MEM (lh_checked refl [i]) e /\
    w (lh_global qt [i]) [] = lh_quot_value k i /\ w (lh_global mk [i]) [] = lh_mk_value k i
    ==> lh_quot_sound k i IN
        lh_el k (lh_eval k w (lh_from_list [i]) u (lh_quot_sound_type qt mk eq_id))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let sized = ASSUME `oc_sizes (k:num->A->bool)` in
  let value th = REWRITE_RULE[LH_DELIVERS;LH_NEXT_ARG]
    (MATCH_MP (ISPECL [`k:num->A->bool`;`i:num`] th) sized) in
  ASSUME_TAC(CONJUNCT2(CONJUNCT2(value LH_QUOT_VALUE_FULL))) THEN
  ASSUME_TAC(CONJUNCT2(CONJUNCT2(value LH_MK_VALUE_FULL))) THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(value LH_QUOT_SOUND_FULL))) THEN
  ASM_REWRITE_TAC[LH_QUOT_SOUND_TYPE;LET_DEF;LET_END_DEF;LH_CALL;LH_APPS;LH_EVAL;LH_PUSH;
    num_CONV `4`;num_CONV `3`;num_CONV `2`;num_CONV `1`;LH_TWICE;LH_LEVAL;MAP;
    LH_FROM_LIST;LENGTH;LT;EL;HD;LH_RELTYPE;LH_ARROW] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REPLICATE_TAC 5 (MATCH_MP_TAC LH_PI_CONG THEN REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_RELTYPE;LH_ARROW]) THEN
  ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF;LH_RUN_ARGS] LH_IDENTITY_FIBRE) THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`refl:num`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP (ISPEC `k:num->A->bool` LH_EL_POINTS) sized]) THEN ASM_SIMP_TAC[LH_QUOT_LAWS;LH_MK_IN]);;

let LH_HISTORY_QUOTIENT_ENTRIES = prove
 (`!k:num->A->bool raw limit l e w.
    lh_history_inv k raw limit l e w ==> lh_quotient_entries k w e`,
  REWRITE_TAC[LH_HISTORY_INV;LH_ARITHMETIC_PREFIX;LH_REALIZED_PREFIX;LH_PREFIX_READY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_CONCRETE_HANDLER] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_COMBINED_ENTRIES) THEN
  EXISTS_TAC `limit:num` THEN REWRITE_TAC[LH_TABLE_HISTORY] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`limit:num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_FACTS)) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LH_CONCRETE_HANDLER] THEN MESON_TAC[]);;
