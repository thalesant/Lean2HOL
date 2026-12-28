(* The ghost is only used by the second calculation. Its first value
   is fixed in the parameter assignment. No type for the ghost is used. *)
let LH_PAINT_VALUE = prove
 (`!a P g n b k:num->A->bool w r base d.
    lh_painted P g n a b /\ lh_shifted base n d /\
    (!p. P p ==> lh_eval k w r base p = w (lh_global g []) [])
    ==> lh_eval k w r d b = lh_eval k w r d a`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_PAINTED] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_EVAL; MAP] THENL
   [MP_TAC(AP_TERM `lh_eval (k:num->A->bool) w r d`
      (ASSUME `lh_apply a0 a1 = lh_weaken n p`)) THEN
    FIRST_ASSUM(fun th -> let eq = GEN_REWRITE_RULE I [LH_SHIFTED] th in
      ASM_SIMP_TAC[LH_EVAL; LH_WEAKEN; LH_EVAL_RENAME; eq]) THEN MESON_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(fun ih ->
    let rule = REWRITE_RULE[IMP_CONJ] ih in
    FIRST_ASSUM(fun p -> let inst = MATCH_MP rule p in
      if is_forall(concl inst) then ASSUME_TAC inst else failwith "induction"))) THEN
  ASM_SIMP_TAC[] THEN TRY (AP_TERM_TAC THEN ABS_TAC) THEN
  ASM_MESON_TAC[LH_SHIFTED_PUSH]);;
