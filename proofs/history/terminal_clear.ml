(* Terminal cases of LH_CLEAR_SPINE_IFF. Products are covered by
   LH_PRODUCT_UNMASKED. Quotients include the collapsed proof case. *)
let LH_CLASS_UNMASKED = prove
 (`!k:num->A->bool N h z.
    oc_sizes k /\ z IN lh_class k h /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7)
    ==> ~N z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `h:num`; `z:A`] LH_CLASS_LABEL) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o CONJUNCT2 o C MATCH_MP th)) THEN
  ASM_SIMP_TAC[LH_BASIC_LABELS] THEN CONV_TAC NUM_REDUCE_CONV);;

let LH_MK_UNMASKED = prove
 (`!k:num->A->bool N i a r x.
    oc_sizes k /\ a IN lh_class k i /\
    (!z. N z ==> ~(z = lh_star k) /\ lh_label k z = 7)
    ==> ~N (lh_mk k i a r x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `i = 0` THENL
   [ASM_REWRITE_TAC[LH_MK] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`a:A`;`r:A`] LH_QUOT_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[LH_MK] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o CONJUNCT2 o C MATCH_MP th)) THEN
  ASM_SIMP_TAC[LH_QCLASS; LH_LABEL_TAG; ALL; LH_NAT_VALID;
    MATCH_MP LH_STAGE_VALID (ASSUME `a IN lh_stage (k:num->A->bool) i`);
    MATCH_MP LH_STAGE_VALID (ASSUME
      `lh_code k (lh_edges k a r) IN lh_stage (k:num->A->bool) i`);
    MATCH_MP LH_STAGE_VALID (CONJUNCT1(SPEC `x:A` (ASSUME
      `!x. lh_code k (lh_orbit k a r x) IN lh_stage (k:num->A->bool) i /\
           lh_elts k (lh_code k (lh_orbit k a r x)) = lh_orbit k a r x`)))] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let LH_SPINE_BEFORE_LAST = prove
 (`!xs k:num->A->bool w e m r cap g N d p f a b z.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!x. p x ==> lh_derives e m r cap x) /\
    lh_spine r cap p g f a (APPEND xs [z]) b
    ==> lh_clear N (lh_eval k w r d) f xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; LH_SPINE; LH_CLEAR] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ALL_TAC; CONJ_TAC THENL
     [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;
        `p:lh_goal->bool`;`lh_plug h t'`;`b:lh_term`;`z:lh_term`] THEN ASM_REWRITE_TAC[]]] THEN
  MATCH_MP_TAC LH_SPINE_HEAD_UNMASKED THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;`p:lh_goal->bool`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_HAS]) THEN REWRITE_TAC[LH_HAS] THEN ASM_MESON_TAC[]);;
