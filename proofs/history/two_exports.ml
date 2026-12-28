(* Evaluate the three stored signatures.  The method type contains
   the curried constructor, whose equality with the node is on-domain. *)
let LH_TWO_HEADER_VALUE = prove
 (`!k:num->A->bool s. oc_sizes k ==>
    lh_two_root k s IN lh_el k (lh_two_pi k (\a b. lh_sort k (SUC 0)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `r = lh_select_levels [] (lh_two_record s) []` THEN
  ABBREV_TAC `cap = lh_select_cap [] (lh_two_record s)` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_initial (k:num->A->bool)`;`[]:lh_item list`;
    `0`;`r:num->num`;`cap:num`;`[lh_two_family]`;`[]:lh_instance list`;
    `[]:lh_hit list`;`[lh_two_family]`;`lh_two_views`;`[lh_two_pack]`;`lh_two_out`]
    LH_ROOT_LIVE) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "cap" THEN EXPAND_TAC "r" THEN
    ASM_REWRITE_TAC[LH_LIVE_EMPTY; LH_INDEXED; MEM;
       REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_SELECTED]; ALL_TAC] THEN
  REWRITE_TAC ([LET_DEF; LET_END_DEF; HD; APPEND; GSYM LH_TWO_ROOTS]
    @ lh_two_header_rules) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_two_roots (k:num->A->bool) r cap`;
    `lh_permit r (lh_headers 0 [lh_two_family])`;
    `lh_value_req 0 [] (lh_header lh_two_family)`;`r:num->num`] LH_LIVE_EXPORTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_EXPORT] THEN MAP_EVERY EXISTS_TAC
     [`0`;`0`;`lh_header lh_two_family`;`[]:num list`] THEN
    REWRITE_TAC ([MEM] @ lh_two_rules);
    REWRITE_TAC[LH_MEETS] THEN DISCH_THEN(MP_TAC o SPEC `\i:num. lh_star (k:num->A->bool)`) THEN
    ASM_REWRITE_TAC ([LH_TWO_ROOT; LH_TWO_PI; LH_EVAL; LH_LEVAL] @ lh_two_rules)]);;

let LH_TWO_SIGNATURES = prove
 (`!k:num->A->bool D w r d.
    oc_sizes k /\ lh_two_fibres k D /\ lh_two_values k D w ==>
    lh_eval k w r d (lh_header lh_two_family) =
      lh_two_pi k (\a b. lh_sort k (SUC 0)) /\
    lh_eval k w r d (lh_con_type 0 lh_two_family lh_two_con) =
      lh_two_pi k (\a b. lh_run_args k D [a;b]) /\
    lh_eval k w r d (lh_peer_type [] lh_two_views (lh_succ lh_zero) 0) =
      lh_two_peer_type k D`,
  REWRITE_TAC[LH_TWO_VALUES; ARITH_RULE `1 = SUC 0`] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC ([LH_EVAL; LH_LEVAL; LH_TWO_CON; LH_PUSH; LH_TWO_PEER_TYPE;
    LH_TWO_MOT; LH_TWO_OVER; LH_TWO_AFTER; LH_TWO_BRANCH; LH_TWO_TARGET;
    LH_TWO_PI; LH_RUN_ARGS] @ lh_two_generated) THEN
  MATCH_MP_TAC LH_PI_CONG THEN REWRITE_TAC[LH_TWO_AFTER; LH_TWO_BRANCH; LH_TWO_TARGET;
    LH_TWO_OVER; LH_TWO_PI; LH_RUN_ARGS] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_PI_CONG THEN REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC LH_PI_CONG THEN ASM_SIMP_TAC[LH_EL_POINTS] THEN
    REPEAT STRIP_TAC) THEN
  ASM_SIMP_TAC[REWRITE_RULE[LH_RUN_ARGS] LH_TWO_CTOR_LAWS]);;

let LH_TWO_EXPORTS = prove
 (`!k:num->A->bool raw s r j.
    oc_sizes k /\ lh_export (lh_permit s lh_two_out) j ==>
      lh_meets k (lh_two_table k raw s) r j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_two_root (k:num->A->bool) s`;
    `lh_two_table (k:num->A->bool) raw s`] LH_TWO_SIGNATURES) THEN
  ASM_SIMP_TAC[LH_TWO_ROOT_FIBRES; LH_TWO_VALUES_AT] THEN DISCH_TAC THEN
  UNDISCH_TAC `lh_export (lh_permit s lh_two_out) j` THEN
  REWRITE_TAC[LH_EXPORT; LH_TWO_ENV; MEM; distinctness "lh_item";
    injectivity "lh_item"] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `a:lh_term`
   (X_CHOOSE_THEN `ns:num list`
    (CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))
     MP_TAC))))) THEN
  ASM_REWRITE_TAC[LENGTH_EQ_NIL; ARITH] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[LH_MEETS; REWRITE_RULE[LH_TWO_VALUES] LH_TWO_VALUES_AT;
    LH_TWO_CTOR_LAWS; LH_TWO_PEER_LAWS; LH_TWO_ROOT_FIBRES; LH_TWO_HEADER_VALUE]);;

let LH_TWO_AGREE = prove
 (`!k:num->A->bool raw s w.
    lh_agrees (lh_vocab (lh_permit s lh_two_out)) (lh_two_table k raw s) w
    ==> lh_two_values k (lh_two_root k s) w`,
  REWRITE_TAC[LH_AGREES] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`s:num->num`] LH_TWO_VALUES_AT) THEN
  REWRITE_TAC[LH_TWO_VALUES] THEN
  SUBGOAL_THEN `lh_global 0 [] IN lh_vocab (lh_permit s lh_two_out) /\
    lh_global 1 [] IN lh_vocab (lh_permit s lh_two_out) /\
    lh_global 2 [] IN lh_vocab (lh_permit s lh_two_out) /\
    (!i. lh_projection 0 i IN lh_vocab (lh_permit s lh_two_out))` ASSUME_TAC THENL
   [REWRITE_TAC[LH_VOCAB; IN_ELIM_THM; LH_TWO_ENV; MEM; distinctness "lh_item";
       injectivity "lh_item"; LH_SYMBOL_INJ; distinctness "lh_symbol"] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
    REWRITE_TAC ([MAP; MEM] @ lh_two_header_rules) THEN MESON_TAC[];
    ASM_SIMP_TAC[]]);;

let LH_TWO_PRIMITIVES = prove
 (`!k:num->A->bool w s m r cap.
    lh_primitives_ready k w (lh_permit s lh_two_out) m r cap /\
    lh_q_domains k w (lh_permit s lh_two_out) m r cap`,
  REWRITE_TAC[LH_PRIMITIVES_READY; LH_Q_DOMAINS; LH_QMAJOR; LH_TWO_NO_ROLES]);;
