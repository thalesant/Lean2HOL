(* The original constructor check reads its stored parameter list. The
   elimination test on the expanded singleton reads the shared one. *)
let LH_EXPANDED_PARAMETERS = prove
 (`!e m r cap fs ps h keys hits f vs c qs fields js.
    ~(fs = []) /\ ps = lh_pars (HD fs) /\
    lh_expansion e m r cap fs ps h keys hits [f] vs /\
    lh_check_families e m r cap [f] ps h /\
    lh_ctors f = [lh_con c qs fields js]
    ==> lh_pars f = ps /\
        let p = lh_derives (APPEND e (lh_permit r (lh_headers m [f]))) m r cap in
        lh_align r cap p [] ps qs /\ p (lh_ctx (APPEND qs fields)) /\
        lh_field_size p r cap h qs fields`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[LH_WR_COMMON; HD];
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_CHECK_FAMILIES]) THEN
    ASM_REWRITE_TAC[ALL; LH_CTOR_OK; LET_DEF; LET_END_DEF] THEN SIMP_TAC[]]);;

let LH_DISTINCT_PARAMETER = prove
 (`!e r. let u = lh_imax_expr (lh_param 0) lh_zero in
          let ps = [lh_assume (lh_sort_tm lh_zero)] and qs = [lh_assume (lh_sort_tm u)] in
          ~(ps = qs) /\ lh_align r 1 (lh_derives e 1 r 1) [] ps qs`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; CONS_11; LH_ENTRY_INJ; LH_TERM_INJ;
    LH_LEVEL_DISTINCT] THEN REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [LH_ALIGN] THEN
  MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`; `lh_sort_tm (lh_imax_expr (lh_param 0) lh_zero)`;
    `[]:lh_entry list`] THEN REWRITE_TAC[LH_ALIGN; LH_TYPE_EQ] THEN
  EXISTS_TAC `lh_succ lh_zero` THEN REWRITE_TAC[LH_LEVAL; ARITH] THEN
  MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx []]` THEN
  REWRITE_TAC[ALL; MEM; LH_EMPTY_CTX; LH_SCOPED; LH_SCOPE; LH_USCOPE; LH_PARAMS;
    LH_LVARS; UNION_EMPTY; IN_SING; NOT_IN_EMPTY; FORALL_UNWIND_THM2; ARITH; LH_EQUATION] THEN
  DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`lh_zero`; `lh_imax_expr (lh_param 0) lh_zero`] THEN
  REWRITE_TAC[LH_SORT_GUARD; LH_LEQUIV; LH_LEVAL; LH_IMAX; ARITH]);;

let LH_PARAMETER_AS_PROP = prove
 (`!e r u. lh_lscope 1 u /\ lh_lequiv u lh_zero ==>
     lh_has (lh_derives e 1 r 1) [lh_assume (lh_sort_tm u)] (lh_var 0) (lh_sort_tm lh_zero)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_leval r u = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LEQUIV; LH_LEVAL]; ALL_TAC] THEN
  MATCH_MP_TAC LH_BOUNDED_PROP THEN EXISTS_TAC `u:lh_level` THEN
  ASM_REWRITE_TAC[ARITH; LH_HAS] THEN
  SUBGOAL_THEN `lh_derives e 1 r 1 (lh_ctx [lh_assume (lh_sort_tm u)])` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`e:lh_item list`; `1`; `r:num->num`; `1`; `[]:lh_entry list`;
      `lh_sort_tm u`; `lh_succ u`] LH_ADD_ASSUMPTION) THEN
    ASM_SIMP_TAC[LH_EXT; APPEND; LH_LEVAL; LH_SORT_INTRO; ARITH]; ALL_TAC] THEN
  MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx [lh_assume (lh_sort_tm u)]]` THEN
  ASM_REWRITE_TAC[ALL; MEM; LH_SCOPED; LH_SCOPE; LH_USCOPE; LH_PARAMS; GSYM LH_LSCOPE;
    NOT_IN_EMPTY; LENGTH; LT_0; LH_EQUATION] THEN
  DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN DISJ1_TAC THEN EXISTS_TAC `0` THEN
  REWRITE_TAC[LH_LOCAL; LENGTH; LT_0; REVERSE; APPEND; EL; HD; LH_EMAP; LH_WEAKEN; LH_RENAME]);;

let LH_BOTH_SPELLINGS = prove
 (`!e r. let u = lh_imax_expr (lh_param 0) lh_zero in
          let ps = [lh_assume (lh_sort_tm lh_zero)] and qs = [lh_assume (lh_sort_tm u)] in
          ~(ps = qs) /\ lh_align r 1 (lh_derives e 1 r 1) [] ps qs /\
          lh_wr_fields e 1 r ps [] [lh_assume (lh_var 0)] /\
          lh_wr_fields e 1 r qs [] [lh_assume (lh_var 0)]`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`e:lh_item list`; `r:num->num`] LH_DISTINCT_PARAMETER) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_WR_FIELDS; MEM; LH_ENTRY_INJ; UNWIND_THM2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_WR_STATUS] THEN
  CONJ_TAC THEN EXISTS_TAC `lh_var 0` THEN REWRITE_TAC[] THEN GEN_TAC THEN
  MAP_EVERY EXISTS_TAC [`[]:(num#num list)list`; `1`] THEN
  REWRITE_TAC[LH_WR_KEYS; MAP; APPEND; ALL; LH_HAS] THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP LH_WR_LIFT) THEN
  MATCH_MP_TAC (REWRITE_RULE[LH_HAS] LH_PARAMETER_AS_PROP) THEN
  REWRITE_TAC[LH_LEQUIV; LH_LEVAL; LH_LSCOPE; LH_LVARS; LH_IMAX; IN_SING;
    UNION_EMPTY; NOT_IN_EMPTY; FORALL_UNWIND_THM2; ARITH]);;
