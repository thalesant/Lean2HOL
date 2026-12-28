let LH_SPINE_READS = prove
 (`!xs s r f. lh_reads s r (lh_apps f xs) <=>
    lh_reads s r f /\ ALL (lh_reads s r) xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_APPS; ALL; LH_READS; CONJ_ASSOC]);;

let LH_CLOSE_PARALLEL = prove
 (`!ds k:num->A->bool w v r d s t js.
    lh_agrees s w v /\ lh_binders ds /\ lh_reads s r (lh_close ds (lh_apps t js))
    ==> lh_parallel k w r d ds v r d ds
          (\u. MAP (lh_eval k w r u) js) (\u. MAP (lh_eval k v r u) js)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_CLOSE; ITLIST; LH_PARALLEL; LH_BINDERS;
    ALL; LH_SPINE_READS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN ASM_MESON_TAC[LH_EVAL_AGREE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_ENTRY_INJ; CONS_11] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `h = lh_assume a`; LH_BIND; LH_READS; LH_CLOSE; LH_BINDERS]) THEN
  MAP_EVERY EXISTS_TAC [`a:lh_term`;`a:lh_term`;`t:lh_entry list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_EVAL_AGREE]);;

let LH_CTOR_STABLE = prove
 (`!a k:num->A->bool w v e m r cap fs ps h f d.
    lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_ctor_ok e m r cap fs ps h f a /\ lh_binders (lh_fields a)
    ==> lh_ctor_meaning k w r d a = lh_ctor_meaning k v r d a`,
  MATCH_MP_TAC LH_CTOR_INDUCT THEN
  REWRITE_TAC[LH_CTOR_OK; LET_DEF; LET_END_DEF; LH_HAS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_PARALLEL_MEANING THEN
  REWRITE_TAC[LH_FIELDS; LH_RESULTS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_FIELDS; LH_CON_TAIL; LH_CALL; LH_APPS_APPEND]) THEN
  MATCH_MP_TAC LH_CLOSE_PARALLEL THEN
  ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_KNOWN_EQ; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS]);;
