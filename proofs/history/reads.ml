let LH_READS_MONO = prove
 (`!a s t r. s SUBSET t /\ lh_reads s r a ==> lh_reads t r a`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_READS; SUBSET] THEN MESON_TAC[]);;

let LH_READS_RENAME = prove
 (`!a s r f. lh_reads s r (lh_rename f a) <=> lh_reads s r a`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_READS; LH_RENAME]);;

let LH_READS_LIFT = prove
 (`!s r f. (!i. lh_reads s r (f i)) ==> !i. lh_reads s r (lh_lift f i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[LH_LIFT_CLAUSES; LH_READS; LH_READS_RENAME]);;

let LH_READS_SUB = prove
 (`!a s r f. lh_reads s r a /\ (!i. lh_reads s r (f i)) ==> lh_reads s r (lh_sub f a)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_READS; LH_SUB] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_READS_LIFT]);;

let LH_READS_PLUG = prove
 (`!s r a b. lh_reads s r a /\ lh_reads s r b ==> lh_reads s r (lh_plug a b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_PLUG] THEN MATCH_MP_TAC LH_READS_SUB THEN
  ASM_REWRITE_TAC[] THEN INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH; LH_READS]);;

let LH_READS_INST = prove
 (`!a s r f. lh_reads s r (lh_inst f a) <=> lh_reads s (lh_leval r o f) a`,
  REWRITE_TAC[LH_INST] THEN MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_READS; LH_MAP_LEVELS; LH_LEVAL_SUB; GSYM MAP_o; o_DEF; ETA_AX]);;

let LH_READS_GROUND = prove
 (`!a s r q. lh_reads s q (lh_ground r a) <=> lh_reads s r a`,
  REWRITE_TAC[LH_GROUND] THEN MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_READS; LH_MAP_LEVELS; LH_NUMLEVEL_EVAL; GSYM MAP_o; o_DEF; ETA_AX]);;

let LH_KEY_READS = prove
 (`!s r n a. lh_uscope n a /\ lh_reads s r a
    ==> lh_reads s (lh_from_list (list_of_seq r n)) a`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`n:num`;`r:num->num`;`a:lh_term`] LH_KEY_TERM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `lh_reads (s:lh_symbol->bool) r`) THEN
  ASM_REWRITE_TAC[LH_READS_GROUND]);;

let LH_READS_ENTRY = prove
 (`!a s r f. lh_entry_reads s r (lh_emap (lh_rename f) a) <=> lh_entry_reads s r a`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_EMAP; LH_ENTRY_READS; LH_READS_RENAME]);;

let LH_READS_SNOC = prove
 (`!s r g a. lh_treads s r (APPEND g [a]) <=> lh_treads s r g /\ lh_entry_reads s r a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_TREADS] THEN
  GEN_REWRITE_TAC LAND_CONV [LH_FORALL_INDEX] THEN
  REWRITE_TAC[LH_LOCAL_LAST; LH_LOCAL_PREV; LH_WEAKEN] THEN
  MESON_TAC[LH_READS_ENTRY]);;

let LH_REQUEST_MONO = prove
 (`!j s t r. s SUBSET t /\ lh_supported s r j ==> lh_supported t r j`,
  MATCH_MP_TAC LH_REQUEST_INDUCT THEN REWRITE_TAC[LH_SUPPORTED; LH_TREADS] THEN
  SUBGOAL_THEN `!a s t r. s SUBSET t /\ lh_entry_reads s r a ==> lh_entry_reads t r a`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_ENTRY_READS] THEN MESON_TAC[LH_READS_MONO];
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_MESON_TAC[SUBSET; LH_READS_MONO; SUBSET_TRANS]]);;
