(* Compare the arguments in the temporary public table and in the table
   with private aliases. K.52 supplies their support in the former. *)
let LH_K52_ARGUMENTS = prove
 (`!k:num->A->bool v u sigs m r cap ps us qs f d.
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) v u /\ lh_k52 sigs m r cap ps us qs f
    ==> MAP (lh_eval k v r d) qs = MAP (lh_eval k u r d) qs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_reads (lh_vocab sigs) r (lh_call (lh_name f) us qs)` MP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_K52; LET_DEF; LET_END_DEF]) THEN
    SUBGOAL_THEN `lh_known sigs r (lh_derives sigs m r cap)` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS];
      ASM_MESON_TAC[LH_KNOWN_PREFIX]];
    REWRITE_TAC[LH_CALL; LH_SPINE_READS; GSYM ALL_MEM] THEN STRIP_TAC THEN
    MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[LH_EVAL_AGREE]]);;

let LH_OWNER_HEIGHT = prove
 (`!old b bound fs ps h f r g us qs l.
    lh_check_families old (LENGTH us) b bound fs ps h /\ MEM f fs /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\ lh_q1 r l (lh_special g us qs f)
    ==> lh_leval b h = lh_leval r l`,
  REWRITE_TAC[LH_CHECK_FAMILIES; GSYM ALL_MEM; LH_Q1; LH_SPECIAL; LH_HEIGHT; LH_LEVAL_SUB] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_HEADER_OK] o C MATCH_MP (ASSUME `MEM (f:lh_family) fs`)) THEN
  REWRITE_TAC[LH_HEADER_OK; LET_DEF; LET_END_DEF; LH_LEQUIV; LH_LSCOPE] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `lh_leval b (lh_height f)` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `lh_leval (lh_leval r o lh_actuals us) (lh_height f)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC LH_LEVAL_AGREE; ASM_MESON_TAC[]] THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i < LENGTH (us:lh_level list)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(AP_TERM `EL i:num list->num` (SPECL [`r:num->num`;`us:lh_level list`] LH_ARGUMENT_KEY)) THEN
  MP_TAC(AP_TERM `EL i:num list->num` (ASSUME `list_of_seq b (LENGTH us) = MAP (lh_leval r) us`)) THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN MESON_TAC[]);;

let LH_OWNER_CTORS = prove
 (`!k:num->A->bool w v y old b bound fs ps h f r us qs d u.
    lh_check_families old (LENGTH us) b bound fs ps h /\ MEM f fs /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    LENGTH qs = LENGTH (lh_pars f) /\ MAP (lh_eval k v r d) qs = MAP (lh_eval k w r d) qs /\
    lh_walk_fields k y b (\j. lh_star k) (lh_pars f) (MAP (lh_eval k v r d) qs) u
    ==> lh_ctor_meanings k w (lh_leval r o lh_actuals us) (lh_eval k w r d o lh_feed lh_var qs) f =
        lh_ctor_meanings k w b u f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_MEANINGS_AT THEN
  MAP_EVERY EXISTS_TAC [`old:lh_item list`;`LENGTH (us:lh_level list)`;`bound:num`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`] THEN
  ASM_REWRITE_TAC[LH_ARGUMENT_KEY; o_THM] THEN
  MATCH_MP_TAC LH_WALK_COORDINATES THEN
  MAP_EVERY EXISTS_TAC [`y:lh_symbol->A list->A`;`b:num->num`;`\j:num. lh_star (k:num->A->bool)`] THEN
  ASM_MESON_TAC[]);;
