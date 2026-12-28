(* P.{u} : Prop, with a changing instance key. There is no finite
   common bound for the displayed use P.{u} at all assignments. *)
let LH_WR_PROP_NODES = new_definition
 `lh_wr_prop_nodes (s:num->num) =
    [(lh_ordinary 4 1 (lh_sort_tm lh_zero) lh_postulate,s,[]:(num->num)list)]`;;

let LH_WR_PROP_AT = prove
 (`!s. let e = [lh_sig 4 1 (lh_sort_tm lh_zero); lh_checked 4 [s 0]] in
    lh_wr_validations lh_catalog (SUC (s 0)) [] (lh_wr_prop_nodes s) /\
    lh_wr_run [] (MAP lh_wr_node (lh_wr_prop_nodes s)) = e /\
    lh_has (lh_derives e 1 s (SUC (s 0))) [] (lh_const_tm 4 [lh_param 0])
           (lh_sort_tm lh_zero)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_WR_PROP_NODES; LH_WR_EXTRACT; MAP;
    LH_WR_HISTORY; LH_WR_STEP; LH_WR_NODE; LH_WR_PUBLIC_ITEMS; LH_WR_TRANSACTION;
    LH_WR_RUN; LH_WR_ITEMS; LH_FRESH_ONE; LH_PUBLIC_BODY; LH_ORDINARY_OK;
    LH_BODY_OK; LH_CONCAT_MAP; LH_GRANTS; LH_GRANT; LH_FORMAL_KEY; ITLIST;
    NOT_CONS_NIL; FST; SND; ALL; MEM; APPEND; num_CONV `1`; list_of_seq;
    LH_FORM; LH_TYPE_EQ; LH_HAS] THEN
  GEN_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC `lh_succ lh_zero` THEN
    REWRITE_TAC[LH_LEVAL; LE_SUC; LE_0] THEN MATCH_MP_TAC LH_SORT_INTRO THEN
    REWRITE_TAC[LH_LSCOPE; LH_LVARS; NOT_IN_EMPTY; LH_LEVAL; LT_0]; ALL_TAC] THEN
  MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx []]` THEN
  REWRITE_TAC[ALL; MEM; LH_EMPTY_CTX; LH_SCOPED; LH_SCOPE; LH_USCOPE; LH_PARAMS;
    LH_COLLECT_CLAUSES; LH_LVARS; UNION_EMPTY; NOT_IN_EMPTY; IN_SING; LH_EQUATION] THEN
  REPEAT(CONJ_TAC THENL [SIMP_TAC[LT_0] THEN NO_TAC; ALL_TAC]) THEN DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN
  REPLICATE_TAC 2 DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`4`; `[lh_param 0]`; `[lh_param 0]`] THEN
  REWRITE_TAC[ALL2; LH_LEQUIV; LH_DECL; LH_INSTANCE_OK; MEM; MAP; LH_LEVAL;
     LH_ARGUMENTS; ALL; LENGTH; LH_LSCOPE; LH_LVARS; IN_SING; FORALL_UNWIND_THM2; LT_0] THEN
  SUBGOAL_THEN `s 0 <= SUC (s 0)` ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  ASM_MESON_TAC[LH_INST; LH_MAP_LEVELS; LH_LSUB; LT_0; num_CONV `1`]);;

let LH_WR_CHANGING_KEYS = prove
 (`!r. let e = [lh_sig 4 1 (lh_sort_tm lh_zero); lh_checked 4 [r 0]] in
       let a = lh_const_tm 4 [lh_param 0] in
       lh_wr_status e 1 r [] a /\
       lh_wr_event (\n. lh_proof_field e 1 r n [] a) /\
       (!j. MEM (lh_checked 4 [j]) e <=> j = r 0)`,
  GEN_TAC THEN MP_TAC(ISPECL
    [`lh_wr_prop_nodes`; `[lh_ordinary 4 1 (lh_sort_tm lh_zero) lh_postulate]`;
     `lh_catalog`; `1`; `[]:lh_family list`; `[]:lh_entry list`;
     `lh_const_tm 4 [lh_param 0]`] LH_WR_FAMILY) THEN
  REWRITE_TAC[LH_HEADERS; MAP; LH_PERMIT; LH_GRANTS; ITLIST; APPEND; APPEND_NIL;
    LET_DEF; LET_END_DEF; MEM; distinctness "lh_item"; injectivity "lh_item"; CONS_11] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `s:num->num` THEN CONJ_TAC THENL
     [REWRITE_TAC[LH_WR_PROP_NODES; MAP; FST]; EXISTS_TAC `SUC (s 0)`] THEN
    MP_TAC(SPEC `s:num->num` LH_WR_PROP_AT) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `r:num->num`) THEN
    REWRITE_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WR_PROP_AT; LH_WR_EVENT] THEN
    MESON_TAC[LH_WR_STATUS_BOUND]]);;
