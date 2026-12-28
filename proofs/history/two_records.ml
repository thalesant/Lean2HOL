(* Inversion here is independent of the caller's validation ceiling. *)
let LH_TWO_SINGLE = prove
 (`!s m r cap f us a c.
    lh_single (lh_permit s lh_two_out) m r cap f us a c ==>
    f = 0 /\ us = [] /\ a = lh_two_family /\ c = lh_two_con`,
  REWRITE_TAC[LH_SINGLE; LH_TWO_ENV; MEM; distinctness "lh_item";
    injectivity "lh_item"; LH_ARGUMENTS] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  REWRITE_TAC[LH_TWO_FAMILY; LH_TWO_CON; LH_CTORS; LH_NAME; MEM; LENGTH_EQ_NIL;
    CONS_11] THEN REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LH_NAME; LH_CTORS; CONS_11] THEN MESON_TAC[]);;

let LH_TWO_PREFIXES = prove
 (`!k:num->A->bool w s m r cap d xs t.
    (lh_supplied_prefix k w (lh_permit s lh_two_out) m r cap d 0 [] xs t <=>
     lh_supplied k w r d (lh_inst (lh_actuals []) (lh_header lh_two_family)) xs t) /\
    (lh_supplied_prefix k w (lh_permit s lh_two_out) m r cap d 1 [] xs t <=>
     lh_supplied k w r d (lh_inst (lh_actuals []) (lh_con_type 0 lh_two_family lh_two_con)) xs t) /\
    (lh_supplied_prefix k w (lh_permit s lh_two_out) m r cap d 2 [] xs t <=>
     lh_supplied k w r d (lh_inst (lh_actuals [])
        (lh_peer_type [] lh_two_views (lh_succ lh_zero) 0)) xs t)`,
  REWRITE_TAC[LH_SUPPLIED_PREFIX; LH_DECL; LH_TWO_ENV; LH_INSTANCE_OK;
    LH_ARGUMENTS; MEM; MAP; ALL; LENGTH; ARITH; distinctness "lh_item";
    injectivity "lh_item"] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN REWRITE_TAC[]);;

let LH_TWO_LIST = prove
 (`!l:A list. LENGTH l = SUC(SUC 0) <=> ?x y. l = [x;y]`,
  REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN MESON_TAC[]);;

let LH_TWO_PLAIN = prove
 (`!k:num->A->bool w s m r cap d i x y t.
    oc_sizes k /\ (i = 0 \/ i = 1) /\
    lh_supplied_prefix k w (lh_permit s lh_two_out) m r cap d i [] [x;y] t
    ==> lh_eval k w r d x IN lh_class k 0 /\ lh_eval k w r d y IN lh_class k 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 DISJ_CASES_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[LH_TWO_PREFIXES] THEN
  ASM_SIMP_TAC ([LH_TWO_CON; LH_INST; LH_MAP_LEVELS; LH_LSUB; LH_SUPPLIED;
    LH_PLUG; LH_SUB; LH_TERM_INJ; LH_EVAL; LH_LEVAL; LH_EL_POINTS] @ lh_two_generated) THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  ASM_SIMP_TAC[LH_PLUG; LH_SUB; LH_TERM_INJ; LH_EVAL; LH_LEVAL; LH_EL_POINTS] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  ASM_SIMP_TAC[LH_PLUG; LH_SUB; LH_TERM_INJ; LH_EVAL; LH_LEVAL; LH_EL_POINTS]);;

let LH_TWO_RAW = prove
 (`!k:num->A->bool D a b.
    oc_sizes k /\ lh_two_fibres k D /\ a IN lh_class k 0 /\ b IN lh_class k 0
    ==> ?l. lh_valid k l /\ ALL (lh_valid k) [a;b] /\
            lh_two_node k D a b = lh_node k l [a;b]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_public_node (k:num->A->bool) (lh_two_node k D a b) 0 0 [a;b]` MP_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_TWO_NODE_LAWS) THEN ASM_SIMP_TAC[];
    REWRITE_TAC[LH_PUBLIC_NODE] THEN STRIP_TAC] THEN
  EXISTS_TAC `lh_tuple (k:num->A->bool) [lh_family k 0 us m h;p;lh_nat k 0]` THEN
  ASM_SIMP_TAC[LH_TUPLE_VALID; ALL; LH_FAMILY_VALID; LH_NAT_VALID]);;

let lh_two_single_tac =
  GEN_REWRITE_TAC I [IMP_CONJ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC o MATCH_MP LH_TWO_SINGLE) THEN
  REWRITE_TAC[LH_TWO_FAMILY; LH_TWO_CON; LH_PARS; LH_INDICES; LH_FIELDS;
    LH_TWO_FIELDS; LH_CNAME; LENGTH; LENGTH_EQ_NIL; LH_TWO_LIST; NOT_CONS_NIL] THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[APPEND] THEN GEN_REWRITE_TAC I [IMP_CONJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:lh_term` (X_CHOOSE_THEN `y:lh_term` SUBST1_TAC));;

let LH_TWO_BUILDS = prove
 (`!k:num->A->bool D w s m r cap.
    oc_sizes k /\ lh_two_fibres k D /\ lh_two_values k D w
    ==> lh_builds k w (lh_permit s lh_two_out) m r cap`,
  REWRITE_TAC[LH_BUILDS; LET_DEF; LET_END_DEF; LH_TWO_VALUES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN lh_two_single_tac THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`s:num->num`;
    `m:num`;`r:num->num`;`cap:num`;`d:num->A`;`1`;`x:lh_term`;`y:lh_term`;
    `out:lh_term`] LH_TWO_PLAIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISJ2_TAC THEN ASM_SIMP_TAC[LH_RUN_CALL; MAP; LH_TWO_CTOR_LAWS; LH_TWO_RAW]);;

let LH_TWO_CASES = prove
 (`!k:num->A->bool D w s m r cap.
    oc_sizes k /\ lh_two_fibres k D /\ lh_two_values k D w
    ==> lh_record_cases k w (lh_permit s lh_two_out) m r cap /\
        lh_projection_table k w (lh_permit s lh_two_out) m r cap`,
  REWRITE_TAC[LH_RECORD_CASES; LH_PROJECTION_TABLE; LH_TWO_VALUES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN lh_two_single_tac;
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC o MATCH_MP LH_TWO_SINGLE) THEN
    ASM_REWRITE_TAC[]] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`s:num->num`;
    `m:num`;`r:num->num`;`cap:num`;`d:num->A`;`0`;`x:lh_term`;`y:lh_term`;
    `out:lh_term`] LH_TWO_PLAIN) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_TWO_NODE_LAWS) THEN
  UNDISCH_TAC `z IN lh_el (k:num->A->bool) (lh_eval k w r d (lh_call 0 [] [x;y]))` THEN
  ASM_SIMP_TAC[LH_RUN_CALL; MAP] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `[lh_eval k w r d x:A;lh_eval k w r d y]` THEN
  ASM_SIMP_TAC[LH_TWO_RAW] THEN
  UNDISCH_TAC `lh_supplied_prefix (k:num->A->bool) w (lh_permit s lh_two_out)
     m r cap d 1 [] [] t` THEN
  REWRITE_TAC ([LH_TWO_PREFIXES; LH_SUPPLIED; LH_TWO_CON; LH_INST;
    LH_MAP_LEVELS; LH_LSUB] @ lh_two_generated) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[LH_TELESCOPE_VALUES; LH_TERM_INJ] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  ASM_SIMP_TAC[LH_EVAL; LH_EL_POINTS; LH_LEVAL] THEN
  REWRITE_TAC[LH_TERM_INJ] THEN CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  ASM_SIMP_TAC[LH_EVAL; LH_EL_POINTS; LH_LEVAL] THEN
  MAP_EVERY EXISTS_TAC [`0`;`[]:lh_level list`;`[lh_var 1;lh_var 0]`] THEN
  REWRITE_TAC[LH_CALL; LH_APPS; ARITH_RULE `1 = SUC 0`]);;
