(* This prefix declares a constant proposition with one irrelevant
   universe parameter. Only the instance at zero was actually checked. *)
let LH_UNUSED_LEVEL_RECORD = new_definition
 `lh_unused_level_record =
    (lh_ordinary 4 1 (lh_sort_tm lh_zero) lh_postulate,
     [lh_sig 4 1 (lh_sort_tm lh_zero)],[[lh_checked 4 [0]]])`;;

let LH_UNUSED_LEVEL_ADMIT = prove
 (`lh_program lh_catalog 1 [] [lh_unused_level_record] /\
   lh_record_run [] [lh_unused_level_record] =
     [lh_sig 4 1 (lh_sort_tm lh_zero);lh_checked 4 [0]]`,
  REWRITE_TAC[LH_UNUSED_LEVEL_RECORD;LH_RECORD_RUN;LH_RECORD_OUT;LH_STEP_CHECK;LH_PROGRAM;
    LH_CONCAT_MAP;FST;SND;ITLIST;I_THM;APPEND;NOT_CONS_NIL;ALL;LH_PAYLOAD] THEN
  EXISTS_TAC `\i:num. 0` THEN
  REWRITE_TAC[LH_TRANSACTION;LH_ORDINARY_OK;LH_FRESH_ONE;MEM;LH_BODY_OK;LH_PUBLIC_BODY;
    LH_GRANTS;ITLIST;APPEND;LH_GRANT;LH_FORMAL_KEY;LH_FORM;LH_TYPE_EQ;
    num_CONV `1`;list_of_seq] THEN
  EXISTS_TAC `lh_succ lh_zero` THEN
  CONJ_TAC THENL [REWRITE_TAC[LH_LEVAL;LE_REFL];MATCH_MP_TAC LH_SORT_INTRO THEN
    REWRITE_TAC[LH_LSCOPE;LH_LVARS;NOT_IN_EMPTY;LH_LEVAL] THEN ARITH_TAC]);;

let LH_TEMPLATE_HAS_PROP = prove
 (`!m s n. let e = lh_record_run [] [lh_unused_level_record] in
    1 <= n ==> lh_has (lh_derives (CONS lh_templates e) m s n) []
      (lh_const_tm 4 [lh_succ lh_zero]) (lh_sort_tm lh_zero)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;CONJUNCT2 LH_UNUSED_LEVEL_ADMIT;LH_HAS] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx []]` THEN
  REWRITE_TAC[ALL;MEM;LH_EMPTY_CTX;LH_SCOPED;LH_SCOPE;LH_USCOPE;LH_PARAMS;
    LH_COLLECT_CLAUSES;LH_LVARS;UNION_EMPTY;NOT_IN_EMPTY;LH_EQUATION] THEN
  DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN REPLICATE_TAC 2 DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`4`;`[lh_succ lh_zero]`;`[lh_succ lh_zero]`] THEN
  REWRITE_TAC[ALL2;LH_LEQUIV;LH_DECL;LH_INSTANCE_OK;MEM] THEN
  SUBGOAL_THEN `lh_arguments 1 m s n [lh_succ lh_zero]` ASSUME_TAC THENL
   [REWRITE_TAC[LH_ARGUMENTS;ALL;LENGTH;LH_LSCOPE;LH_LVARS;NOT_IN_EMPTY;LH_LEVAL;
                GSYM (num_CONV `1`)] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[LH_INST;LH_MAP_LEVELS;LH_LSUB]]);;

let LH_PROGRAM_TERM_KEY = prove
 (`!l limit m r b g c u a.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\
    lh_has (lh_derives e m r b) g (lh_const_tm c [u]) a
    ==> MEM (lh_checked c [lh_leval r u]) e`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_HAS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_prepared [] /\ lh_indexed []` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LH_INDEXED;MEM;LH_PREPARED;LH_REGISTER;LH_LISTED;LH_BOUND_NAMES;
      LH_ENV_SUPPORT;LH_EXPORT]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_known (lh_record_run [] l) r (lh_derives (lh_record_run [] l) m r b)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC LH_DERIVATION_SUPPORT THEN ASM_MESON_TAC[LH_PROGRAM_NAMES;LH_ALL_KEYS;LH_PREPARED];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_VOCAB_GRANTED) THEN
    EXISTS_TAC `limit:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> MP_TAC(MATCH_MP LH_KNOWN_EQ (CONJ p q)))) THEN
    REWRITE_TAC[LH_READS;MAP] THEN MESON_TAC[]]);;

let LH_TEMPLATE_GAP = prove
 (`let e = lh_record_run [] [lh_unused_level_record] in
    let a = lh_const_tm 4 [lh_succ lh_zero] in
    lh_program lh_catalog 1 [] [lh_unused_level_record] /\
    (!m s. ?b. !n. b <= n ==> lh_has (lh_derives (CONS lh_templates e) m s n) [] a (lh_sort_tm lh_zero)) /\
    (!m s n g t. ~lh_has (lh_derives e m s n) g a t)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;CONJUNCT1 LH_UNUSED_LEVEL_ADMIT] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN EXISTS_TAC `1` THEN
    MATCH_ACCEPT_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TEMPLATE_HAS_PROP); ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_PROGRAM_TERM_KEY) o
      CONJ (CONJUNCT1 LH_UNUSED_LEVEL_ADMIT)) THEN
  REWRITE_TAC[CONJUNCT2 LH_UNUSED_LEVEL_ADMIT;MEM;LH_LEVAL;distinctness "lh_item";
              injectivity "lh_item";CONS_11;NOT_SUC]);;
