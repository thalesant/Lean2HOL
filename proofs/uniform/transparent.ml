(* A delta step, independent of sort-level equality. The argument A
   can in particular be a nullary type constant. *)
let LH_TRANSPARENT_TYPE = prove
 (`!e m r cap g c a u.
    MEM (lh_sig c 0 (lh_sort_tm u)) e /\ MEM (lh_checked c []) e /\
    MEM (lh_delta c 0 a) e /\ lh_inst (lh_actuals []) a = a /\
    lh_lsub (lh_actuals []) u = u /\ lh_scoped m g a /\ lh_lscope m u /\
    lh_derives e m r cap (lh_ctx g)
    ==> lh_derives e m r cap (lh_eq g (lh_const_tm c []) a (lh_sort_tm u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx g]` THEN
  ASM_REWRITE_TAC[ALL; MEM; LH_EQUATION] THEN
  REWRITE_TAC[LH_SCOPED; LH_SCOPE; LH_USCOPE; LH_PARAMS; LH_COLLECT_CLAUSES;
              NOT_IN_EMPTY; GSYM LH_LSCOPE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_SCOPED]) THEN ASM_REWRITE_TAC[] THEN
  REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN REWRITE_TAC[LH_PRINCIPAL] THEN
  DISJ1_TAC THEN REWRITE_TAC[LH_UNFOLD] THEN REPLICATE_TAC 3 DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`c:num`; `0`; `[]:lh_level list`; `a:lh_term`] THEN
  ASM_REWRITE_TAC[LH_DECL; LH_INSTANCE_OK; MAP] THEN
  MAP_EVERY EXISTS_TAC [`0`; `lh_sort_tm u`] THEN
  ASM_REWRITE_TAC[LH_INST; LH_MAP_LEVELS; LH_ARGUMENTS; ALL; LENGTH]);;

let LH_TRANSPARENT_NULLARY = prove
 (`!e m r cap g c f u.
    MEM (lh_sig c 0 (lh_sort_tm u)) e /\ MEM (lh_checked c []) e /\
    MEM (lh_delta c 0 (lh_const_tm f [])) e /\
    lh_lsub (lh_actuals []) u = u /\ lh_lscope m u /\
    lh_derives e m r cap (lh_ctx g)
    ==> lh_derives e m r cap
          (lh_eq g (lh_const_tm c []) (lh_const_tm f []) (lh_sort_tm u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_TRANSPARENT_TYPE THEN
  ASM_REWRITE_TAC[LH_INST; LH_MAP_LEVELS; MAP; LH_SCOPED; LH_SCOPE; LH_USCOPE;
                  LH_PARAMS; LH_COLLECT_CLAUSES; NOT_IN_EMPTY]);;

let LH_TRANSPARENT_VARIABLE = prove
 (`!e m r cap g c a u i.
    MEM (lh_sig c 0 (lh_sort_tm u)) e /\ MEM (lh_checked c []) e /\
    MEM (lh_delta c 0 a) e /\ lh_inst (lh_actuals []) a = a /\
    lh_lsub (lh_actuals []) u = u /\ lh_scoped m g a /\ lh_lscope m u /\
    lh_leval r u <= cap /\ lh_derives e m r cap (lh_ctx g) /\
    lh_local g i (lh_assume (lh_const_tm c []))
    ==> lh_has (lh_derives e m r cap) g (lh_var i) a`,
  REWRITE_TAC[LH_HAS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_CHANGE_TYPE THEN MAP_EVERY EXISTS_TAC [`lh_const_tm c []`; `u:lh_level`] THEN
  ASM_SIMP_TAC[LH_TRANSPARENT_TYPE] THEN
  MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx g]` THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_LOCAL]) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ALL; MEM; LH_SCOPED; LH_SCOPE; LH_USCOPE; LH_PARAMS;
                   LH_COLLECT_CLAUSES; NOT_IN_EMPTY; LH_EQUATION] THEN
  DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN DISJ1_TAC THEN EXISTS_TAC `i:num` THEN
  ASM_REWRITE_TAC[]);;

let LH_TRANSPARENT_HISTORY = new_definition
 `lh_transparent_history (s:num->num) =
    [(lh_ordinary 7 0 (lh_sort_tm (lh_succ lh_zero)) (lh_open_def (lh_sort_tm lh_zero)),
      s,[]:(num->num)list)]`;;

let LH_TRANSPARENT_ENV = new_definition
 `lh_transparent_env =
    [lh_sig 7 0 (lh_sort_tm (lh_succ lh_zero)); lh_delta 7 0 (lh_sort_tm lh_zero);
     lh_checked 7 []]`;;

let LH_TRANSPARENT_ADMIT = prove
 (`!s. lh_wr_validations lh_catalog 2 [] (lh_transparent_history s) /\
       lh_wr_run [] (MAP lh_wr_node (lh_transparent_history s)) = lh_transparent_env`,
  REWRITE_TAC[LH_TRANSPARENT_HISTORY; LH_TRANSPARENT_ENV; LH_WR_EXTRACT; MAP;
    LH_WR_HISTORY; LH_WR_STEP; LH_WR_NODE; LH_WR_PUBLIC_ITEMS; LH_WR_TRANSACTION;
    LH_WR_RUN; LH_WR_ITEMS; LH_FRESH_ONE; LH_PUBLIC_BODY; LH_ORDINARY_OK;
    LH_BODY_OK; LH_CONCAT_MAP; LH_GRANTS; LH_GRANT; LH_FORMAL_KEY; ITLIST;
    NOT_CONS_NIL; FST; SND; ALL; MEM; APPEND; list_of_seq; LH_FORM; LH_TYPE_EQ; LH_HAS] THEN
  GEN_TAC THEN CONJ_TAC THENL [EXISTS_TAC `lh_succ (lh_succ lh_zero)`; ALL_TAC] THEN
  SIMP_TAC[LH_SORT_INTRO; LH_LSCOPE; LH_LVARS; NOT_IN_EMPTY; LH_LEVAL; ARITH]);;

let LH_TRANSPARENT_CHECKS = prove
 (`!r. let p = lh_derives lh_transparent_env 1 r 2 in
       let ps = [lh_assume (lh_sort_tm lh_zero)] and qs = [lh_assume (lh_const_tm 7 [])] in
       ~(ps = qs) /\ lh_align r 2 p [] ps qs /\
       lh_has p ps (lh_var 0) (lh_sort_tm lh_zero) /\
       lh_has p qs (lh_var 0) (lh_sort_tm lh_zero)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; CONS_11; LH_ENTRY_INJ; LH_TERM_DISTINCT] THEN
  GEN_TAC THEN
  SUBGOAL_THEN `lh_derives lh_transparent_env 1 r 2
    (lh_eq [] (lh_const_tm 7 []) (lh_sort_tm lh_zero) (lh_sort_tm (lh_succ lh_zero)))`
    (LABEL_TAC "delta") THENL
   [MATCH_MP_TAC LH_TRANSPARENT_TYPE THEN
    REWRITE_TAC[LH_TRANSPARENT_ENV; MEM; LH_LSUB; LH_INST; LH_MAP_LEVELS; LH_EMPTY_CTX;
      LH_SCOPED; LH_SCOPE; LH_USCOPE; LH_PARAMS; LH_LVARS; LH_LSCOPE; NOT_IN_EMPTY]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [LH_ALIGN] THEN
    MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`; `lh_const_tm 7 []`; `[]:lh_entry list`] THEN
    REWRITE_TAC[LH_ALIGN; LH_TYPE_EQ] THEN EXISTS_TAC `lh_succ lh_zero` THEN
    REWRITE_TAC[LH_LEVAL; ARITH] THEN MATCH_MP_TAC LH_EQ_SYM THEN USE_THEN "delta" ACCEPT_TAC;
    REWRITE_TAC[LH_HAS] THEN MATCH_MP_TAC (MATCH_MP LH_WR_LIFT (ARITH_RULE `1 <= 2`)) THEN
    MATCH_MP_TAC (REWRITE_RULE[LH_HAS] LH_PARAMETER_AS_PROP) THEN
    REWRITE_TAC[LH_LSCOPE; LH_LVARS; NOT_IN_EMPTY; LH_LEQUIV];
    MATCH_MP_TAC LH_TRANSPARENT_VARIABLE THEN
    MAP_EVERY EXISTS_TAC [`7`; `lh_succ lh_zero`] THEN
    SUBGOAL_THEN `lh_derives lh_transparent_env 1 r 2 (lh_ctx [lh_assume (lh_const_tm 7 [])])`
      ASSUME_TAC THENL
     [MP_TAC(ISPECL [`lh_transparent_env`; `1`; `r:num->num`; `2`; `[]:lh_entry list`;
        `lh_const_tm 7 []`; `lh_succ lh_zero`] LH_ADD_ASSUMPTION) THEN
      USE_THEN "delta" (ASSUME_TAC o REWRITE_RULE[LH_HAS] o CONJUNCT1 o MATCH_MP LH_ENDPOINTS) THEN
      ASM_REWRITE_TAC[LH_EXT; APPEND; LH_LEVAL; ARITH]; ALL_TAC] THEN
    ASM_REWRITE_TAC[LH_LOCAL; LENGTH; LT_0; REVERSE; APPEND; EL; HD; LH_EMAP;
       LH_WEAKEN; LH_RENAME; LH_LSUB; LH_INST; LH_MAP_LEVELS; LH_LEVAL; ARITH;
       LH_SCOPED; LH_SCOPE; LH_USCOPE; LH_PARAMS; LH_LVARS; LH_LSCOPE; NOT_IN_EMPTY] THEN
    REWRITE_TAC[LH_TRANSPARENT_ENV; MEM]]);;

let LH_TRANSPARENT_FIELD = prove
 (`!r. let e = lh_wr_run [] (MAP lh_wr_node (lh_transparent_history r)) in
       let ps = [lh_assume (lh_sort_tm lh_zero)] and qs = [lh_assume (lh_const_tm 7 [])] in
       lh_wr_validations lh_catalog 2 [] (lh_transparent_history r) /\
       ~(ps = qs) /\ lh_align r 2 (lh_derives e 1 r 2) [] ps qs /\
       lh_wr_fields e 1 r ps [] [lh_assume (lh_var 0)] /\
       lh_wr_fields e 1 r qs [] [lh_assume (lh_var 0)]`,
  GEN_TAC THEN MP_TAC(SPEC `r:num->num` LH_TRANSPARENT_CHECKS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_TRANSPARENT_ADMIT; LH_WR_FIELDS; MEM; LH_ENTRY_INJ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_WR_STATUS] THEN
  CONJ_TAC THEN EXISTS_TAC `lh_var 0` THEN REWRITE_TAC[] THEN X_GEN_TAC `s:num->num` THEN
  MAP_EVERY EXISTS_TAC [`[]:(num#num list)list`; `2`] THEN
  REWRITE_TAC[LH_WR_KEYS; MAP; APPEND; ALL; LH_HAS] THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP LH_WR_LIFT) THEN
  REWRITE_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF; LH_HAS] LH_TRANSPARENT_CHECKS]);;
