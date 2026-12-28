(* A checked domain or index that omits the expanded names can be
   evaluated on the predecessor, including in extensions of its table. *)
let LH_WITHOUT_HEADERS = prove
 (`!t e b m fs r.
    lh_reads (lh_vocab (APPEND e (lh_permit b (lh_headers m fs)))) r t /\
    lh_absent (MAP lh_name fs) t ==> lh_reads (lh_vocab e) r t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_READS; LH_ABSENT] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_HEADER_VOCAB; MEM_MAP;
    distinctness "lh_symbol"; injectivity "lh_symbol"]);;

let LH_BRANCH_TERM = prove
 (`!k:num->A->bool w y e m r cap fs rho g t a b.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared exp /\ lh_agrees (lh_vocab e) w y /\
    list_of_seq rho m = list_of_seq r m /\ lh_absent (MAP lh_name fs) t /\
    lh_derives exp m r cap (lh_eq g t a b)
    ==> !d. lh_eval k y rho d t = lh_eval k w r d t`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  ABBREV_TAC `exp = APPEND e (lh_permit r (lh_headers m fs))` THEN
  SUBGOAL_THEN `lh_known exp r (lh_derives exp m r cap)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `lh_eval (k:num->A->bool) y r d t` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_SCOPE_EVAL_AT THEN MAP_EVERY EXISTS_TAC [`m:num`;`LENGTH (g:lh_entry list)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_EQ_SUPPORT; ALL; LH_SCOPED];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM] LH_EVAL_AGREE) THEN EXISTS_TAC `lh_vocab e` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_WITHOUT_HEADERS THEN
    MAP_EVERY EXISTS_TAC [`r:num->num`;`m:num`;`fs:lh_family list`] THEN EXPAND_TAC "exp" THEN ASM_MESON_TAC[LH_KNOWN_EQ]]);;

let LH_BRANCH_INDICES = prove
 (`!es k:num->A->bool w y e m r cap fs rho q g c u xs ys js ts d.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared exp /\ lh_agrees (lh_vocab e) w y /\
    list_of_seq rho m = list_of_seq r m /\ ALL (lh_absent (MAP lh_name fs)) js /\
    lh_arg_trace (lh_derives exp m r cap) q g c u xs ys es js ts
    ==> MAP (lh_eval k y rho d) js = MAP (lh_eval k w r d) js`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ARG_TRACE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[MAP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `js = CONS (j:lh_term) rest`; ALL]) THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM; LET_DEF; LET_END_DEF] LH_BRANCH_TERM) THEN
    ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

(* The compact trace uses the comparison table. The written domains
   and targets can be evaluated in the published pack table. *)
let LH_BRANCH_PARALLEL = prove
 (`!bs k:num->A->bool w y e m r cap fs rho q ps h g c u a i js ds ts d.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k exp w /\ lh_agrees (lh_vocab e) w y /\
    list_of_seq rho m = list_of_seq r m /\ lh_fits k w r g d /\
    lh_input_trace exp m r cap (lh_derives exp m r cap) q fs ps h g c u a bs i js ds ts
    ==> lh_parallel k w r (d o u) (MAP lh_assume ds) y rho d bs
          (\z. MAP (lh_eval k w r z) ts) (\z. MAP (lh_eval k y rho z) js)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_INPUT_TRACE] THEN STRIP_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_ENDPOINT_TRACE]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ENDPOINT]) THEN
    ASM_REWRITE_TAC[MAP; LH_PARALLEL] THEN
    TRANS_TAC EQ_TRANS `MAP (lh_eval (k:num->A->bool) w r d) js` THEN CONJ_TAC THEN
    CONV_TAC SYM_CONV THENL
     [MATCH_MP_TAC LH_TRACE_INDICES THEN ASM_MESON_TAC[LH_LIVE];
      MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_BRANCH_INDICES) THEN ASM_MESON_TAC[LH_LIVE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) y rho d b = lh_eval k w r d b` ASSUME_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM; LET_DEF; LET_END_DEF] LH_BRANCH_TERM) THEN
    ASM_MESON_TAC[LH_LIVE; LH_POS_DOMAIN; LH_COMPACT_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d b = lh_eval k w r (d o u) d'` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_DOMAIN_VALUE; LH_LIVE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[MAP; LH_PARALLEL_CONS] THEN GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM LH_TRACE_PUSH] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`fs:lh_family list`;`q:lh_goal->bool`;
    `ps:lh_entry list`;`h':lh_level`;`lh_ext g b`;`lh_ext c d'`;`c':lh_term`;`i:num`] THEN
  ASM_REWRITE_TAC[LH_FITS_EXT]);;
