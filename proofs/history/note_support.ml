(* No new reads from the private, expanded header layer. Keep the
   introducing vocabulary in the statement as well as the final one. *)
let LH_RUN_VOCAB = prove
 (`!l e. lh_vocab e SUBSET lh_vocab (lh_record_run e l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_RECORD_RUN; SUBSET_REFL] THEN
  GEN_TAC THEN TRANS_TAC SUBSET_TRANS `lh_vocab (lh_record_out e h)` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LH_OUT_CONTRIBUTION; LH_VOCAB_APPEND]);;

let LH_HISTORY_NOTE_SUPPORT = prove
 (`!l cap. lh_program lh_catalog cap [] l ==>
    let out = lh_record_run [] l in
    (!m r bound c us a j b.
       lh_decl out m r bound c us a /\ MEM (lh_delta c j b) out ==>
       lh_scope 0 b /\ lh_uscope j b /\
       lh_reads (lh_vocab out) (lh_from_list (MAP (lh_leval r) us)) b) /\
    (!r bs. lh_present out lh_text_roles ==>
       let t = lh_apply (lh_sym out lh_r_oflist) (lh_chars out (lh_scalars bs)) in
       lh_reads (lh_vocab out) r t /\ lh_scope 0 t /\ lh_uscope 0 t) /\
    (!pre a post r m fs ks hits wide vs packs n v peers tys rows z.
       let e = lh_record_run [] pre in
       l = APPEND pre (CONS a post) /\ lh_backs e a r /\
       FST a = lh_inductives m fs ks hits wide vs packs /\
       MEM (lh_peers n v peers tys rows) packs /\ z < LENGTH (lh_rows vs)
       ==> let t = lh_row_body (lh_formals n) vs peers z in
           let b = lh_from_list (list_of_seq r n) in
           lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs z))) t /\
           lh_uscope n t /\ lh_reads (lh_vocab (lh_record_out e a)) b t /\
           lh_reads (lh_vocab out) b t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_DELTA_SUPPORT) THEN
    MAP_EVERY EXISTS_TAC [`cap:num`;`m:num`;`bound:num`;`c:num`;`a:lh_term`] THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_BYTE_SUPPORT) THEN
    EXISTS_TAC `cap:num` THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LH_REQUEST_PREFIX) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`lh_record_run [] pre`;`a:lh_tx#lh_item list#(lh_item list)list`;`r:num->num`;
      `m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
      `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`n:num`;`v:lh_level`;
      `peers:num list`;`tys:(lh_entry list#lh_term)list`;
      `rows:(num#num#num#lh_shape list#lh_term)list`;`z:num`] LH_BACKED_ROW_SUPPORT) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[LH_PROGRAM_APPEND; LH_RECORD_RUN] THEN
    MATCH_MP_TAC LH_READS_MONO THEN
    EXISTS_TAC `lh_vocab (lh_record_out (lh_record_run [] pre) a)` THEN
    ASM_REWRITE_TAC[LH_RUN_VOCAB]]);;
