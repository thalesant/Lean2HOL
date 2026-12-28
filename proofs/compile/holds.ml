(* Holds of a proposition code, distinct from lh_holds on typed equations. *)
let LH_CODE_HOLDS = new_definition
 `lh_code_holds (k:num->A->bool) a <=> lh_star k IN lh_el k a`;;

let LH_CODE_TRUTH = prove
 (`!k:num->A->bool. oc_sizes k ==>
     (!p. lh_code_holds k (lh_prp k p) <=> p) /\
     (!c. c IN lh_class k 0 ==> ((?v. v IN lh_el k c) <=> lh_code_holds k c))`,
  REWRITE_TAC[LH_CODE_HOLDS] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LH_PRP_LAWS] THEN ASM_MESON_TAC[LH_PROOF_IS_STAR]);;

let LH_CODE_FORALL = prove
 (`!k:num->A->bool a b. oc_sizes k /\
    (!x. x IN lh_el k a ==> b x IN lh_class k 0)
    ==> (lh_code_holds k (lh_pi k a b) <=>
         !x. x IN lh_el k a ==> lh_code_holds k (b x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_collapses (k:num->A->bool) a b` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LH_COLLAPSES; GSYM LH_CLASS_ZERO];
    ASM_SIMP_TAC[LH_PI; LH_CODE_TRUTH] THEN
    MATCH_MP_TAC(MESON[] `(!x. q x ==> (p x <=> r x)) ==>
      ((!x:A. q x ==> p x) <=> (!x. q x ==> r x))`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`; `(b:A->A) x`] LH_PROP_CODE) THEN
    ASM_SIMP_TAC[LH_CODE_HOLDS] THEN DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN ASM_SIMP_TAC[LH_PRP_LAWS]]);;

let LH_CODE_EMPTY = prove
 (`!k:num->A->bool b. oc_sizes k ==> lh_code_holds k (lh_pi k (lh_bot k) b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_CODE_FORALL; LH_EL_POINTS; NOT_IN_EMPTY]);;

let LH_COMPILE_HOLDS = prove
 (`!k:num->A->bool e w m r n g p t.
    oc_sizes k /\ lh_interpretation k e w /\
    lh_has (lh_derives e m r n) g p (lh_sort_tm lh_zero) /\
    lh_has (lh_derives e m r n) g t p
    ==> !d. lh_fits k w r g d ==>
          lh_eval k w r d p IN lh_class k 0 /\
          lh_eval k w r d t IN lh_el k (lh_eval k w r d p) /\
          lh_code_holds k (lh_eval k w r d p)`,
  REWRITE_TAC[LH_HAS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let sound = el 2 (CONJUNCTS(REWRITE_RULE[LH_INTERPRETATION] th)) in
    let use x a = MP_TAC(ISPECL [`m:num`;`r:num->num`;`n:num`;`g:lh_entry list`;
        x;x;a;`d:num->A`] sound) in
    use `p:lh_term` `lh_sort_tm lh_zero` THEN use `t:lh_term` `p:lh_term`) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LH_EVAL; LH_LEVAL; LH_EL_POINTS] THEN
  ASM_MESON_TAC[LH_CODE_TRUTH]);;

let LH_COMPILE_CLOSED = prove
 (`!k:num->A->bool e w m r n p t.
    oc_sizes k /\ lh_interpretation k e w /\
    lh_has (lh_derives e m r n) [] p (lh_sort_tm lh_zero) /\
    lh_has (lh_derives e m r n) [] t p
    ==> !d. lh_code_holds k (lh_eval k w r d p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_COMPILE_HOLDS) THEN
  SIMP_TAC[LH_FITS_EMPTY] THEN MESON_TAC[]);;

let LH_COMPILE_WRITTEN = prove
 (`!k:num->A->bool base l cap m r n g p t.
    let records = MAP lh_wr_record l in
    let w = lh_wr_table k (lh_usual_raw k base records) l in
    oc_sizes k /\ lh_wr_history lh_catalog cap [] l /\
    (lh_only_usual records \/ lh_other_tests k base records) /\
    lh_has (lh_derives (lh_wr_run [] l) m r n) g p (lh_sort_tm lh_zero) /\
    lh_has (lh_derives (lh_wr_run [] l) m r n) g t p
    ==> !d. lh_fits k w r g d ==> lh_code_holds k (lh_eval k w r d p)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (MESON[LH_COMPILE_HOLDS]
    `!k:num->A->bool e w m r n g p t.
     oc_sizes k /\ lh_interpretation k e w /\
     lh_has (lh_derives e m r n) g p (lh_sort_tm lh_zero) /\
     lh_has (lh_derives e m r n) g t p
     ==> !d. lh_fits k w r g d ==> lh_code_holds k (lh_eval k w r d p)`) THEN
  MAP_EVERY EXISTS_TAC [`lh_wr_run [] l`; `m:num`; `n:num`; `t:lh_term`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WR_USUAL) THEN
  EXISTS_TAC `cap:num` THEN ASM_REWRITE_TAC[]);;
