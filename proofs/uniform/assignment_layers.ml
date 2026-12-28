let LH_BELOW_SEQ = prove
 (`!m r s. lh_agree_below m r s ==> list_of_seq r m = list_of_seq s m`,
  REWRITE_TAC[LH_AGREE_BELOW] THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [LIST_EQ] THEN SIMP_TAC[LENGTH_LIST_OF_SEQ] THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ]);;

let LH_BELOW_TAG = prove
 (`!m r s. lh_agree_below m r s ==>
     !e cap g a u. lh_has (lh_derives e m s cap) g a (lh_sort_tm u)
        ==> lh_leval r u = lh_leval s u`,
  REWRITE_TAC[LH_HAS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_EQ_SUPPORT) THEN
  REWRITE_TAC[ALL; LH_SCOPED; LH_USCOPE; LH_PARAMS; GSYM LH_LSCOPE] THEN
  ASM_MESON_TAC[LH_BELOW_LEVEL]);;

let LH_BELOW_AT = prove
 (`!m r s. lh_agree_below m r s ==> !e cap.
     lh_type_eq r cap (lh_derives e m s cap) = lh_type_eq s cap (lh_derives e m s cap) /\
     lh_spine r cap (lh_derives e m s cap) = lh_spine s cap (lh_derives e m s cap)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `lh_scoped_premises m (lh_derives e m s cap)` ASSUME_TAC THENL
   [MESON_TAC[LH_DERIVED_PREMISES]; REWRITE_TAC[FUN_EQ_THM] THEN
    ASM_MESON_TAC[LH_BELOW_TYPE_EQ; LH_BELOW_SPINE]]);;

let LH_BELOW_LAYERS = prove
 (`!m r s. lh_agree_below m r s ==>
    (!fs. lh_permit r (lh_headers m fs) = lh_permit s (lh_headers m fs)) /\
    (!fs. lh_grants r (APPEND (lh_headers m fs) (lh_con_sigs m fs)) =
           lh_grants s (APPEND (lh_headers m fs) (lh_con_sigs m fs))) /\
    (!ps vs v peers. lh_permit r (lh_generated_sigs m ps vs v peers) =
                     lh_permit s (lh_generated_sigs m ps vs v peers))`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP LH_BELOW_SEQ) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_SKELETON_TUPLE];
    GEN_TAC THEN GEN_REWRITE_TAC I [GSYM (ISPECL
      [`APPEND (lh_headers m fs) (lh_con_sigs m fs)`;
       `lh_grants r (APPEND (lh_headers m fs) (lh_con_sigs m fs))`;
       `lh_grants s (APPEND (lh_headers m fs) (lh_con_sigs m fs))`] APPEND_LCANCEL)] THEN
    REWRITE_TAC[GSYM LH_PERMIT] THEN MATCH_MP_TAC LH_EQUAL_GRANTS THEN
    REWRITE_TAC[MEM_APPEND; LH_HEADERS; LH_CON_SIGS; LH_MEM_FLAT; MEM_MAP] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_GRANT; LH_FORMAL_KEY];
    ASM_MESON_TAC[LH_GENERATED_TUPLE]]);;

(* At the second valuation reuse the real proof at the first valuation,
   rather than the first valuation's auxiliary template at that point. *)
let LH_BELOW_STATUS = prove
 (`!m r s. lh_agree_below m r s ==> !e g a.
    lh_wr_status e m r g a ==> lh_wr_status e m s g a`,
  REWRITE_TAC[LH_WR_STATUS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `t:num->num` THEN
  ASM_CASES_TAC `t:num->num = s` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `r:num->num`) THEN
    FIRST_ASSUM(fun th -> ASM_REWRITE_TAC[LH_HAS; MATCH_MP LH_BELOW_EQUAL th]);
    ASM_MESON_TAC[]]);;

let LH_BELOW_FIELDS = prove
 (`!m r s. lh_agree_below m r s ==> !zs e g js.
    lh_wr_fields e m r g js zs <=> lh_wr_fields e m s g js zs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!e g a. lh_wr_status e m r g a <=> lh_wr_status e m s g a` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_AGREE_BELOW]) THEN
    ASM_MESON_TAC[REWRITE_RULE[LH_AGREE_BELOW] LH_BELOW_STATUS];
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_WR_FIELDS]]);;

let LH_FINITE_STATUS = prove
 (`!m e r g a. lh_fs r ==>
    (lh_wr_status e m r g a <=>
      !s. lh_fs s ==> ?xs b. (s = r ==> ALL (\i. MEM i e) (lh_wr_keys xs)) /\
         !n. b <= n ==> lh_has (lh_derives (APPEND (lh_wr_keys xs) e) m s n)
                                  g a (lh_sort_tm lh_zero))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_WR_STATUS] THEN
  EQ_TAC THENL [MESON_TAC[]; DISCH_TAC THEN X_GEN_TAC `s:num->num`] THEN
  ASM_CASES_TAC `lh_fs s` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `s:num->num`] LH_BELOW_FINITE) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num->num`) THEN
  FIRST_ASSUM(fun th -> ASM_REWRITE_TAC[LH_HAS; MATCH_MP LH_BELOW_EQUAL th]) THEN
  ASM_MESON_TAC[]);;

(* A single representative works at all ceilings and in every layer.
   Apply this separately at each arity, including inside temporary proofs. *)
let LH_SCOPED_CLAIM = prove
 (`!m r. ?s. lh_fs s /\ lh_agree_below m r s /\
     list_of_seq r m = list_of_seq s m /\
     (!e cap. lh_derives e m r cap = lh_derives e m s cap) /\
     (!e g a. lh_wr_status e m r g a <=> lh_wr_status e m s g a) /\
     (!fs. lh_permit r (lh_headers m fs) = lh_permit s (lh_headers m fs)) /\
     (!ps vs v peers. lh_permit r (lh_generated_sigs m ps vs v peers) =
                      lh_permit s (lh_generated_sigs m ps vs v peers))`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`m:num`; `r:num->num`] LH_BELOW_FINITE) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s:num->num` THEN
  FIRST_ASSUM(fun th -> STRIP_ASSUME_TAC(MATCH_MP LH_BELOW_LAYERS th)) THEN
  FIRST_ASSUM(fun th -> ASM_REWRITE_TAC[MATCH_MP LH_BELOW_SEQ th; MATCH_MP LH_BELOW_EQUAL th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_AGREE_BELOW]) THEN
  ASM_MESON_TAC[REWRITE_RULE[LH_AGREE_BELOW] LH_BELOW_STATUS]);;
