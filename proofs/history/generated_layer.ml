(* A peer signature can differ syntactically from its stored form.
   Prepare the generated layer using formation of the generated type. *)
let LH_GENERATED_MEMBER = prove
 (`!n ps vs v peers t. MEM t (lh_generated_sigs n ps vs v peers) <=>
    ?i. i < LENGTH vs /\ t = lh_sig (EL i peers) n (lh_peer_type ps vs v i)`,
  REWRITE_TAC[LH_GENERATED_SIGS; MEM_MAP; LH_MEM_ENUM] THEN MESON_TAC[]);;

let LH_GENERATED_LAYER = prove
 (`!e exp m r cap ps h wide vs n v peers tys rows.
    lh_prepared e /\ lh_pack_ok e exp m r cap ps h wide vs (lh_peers n v peers tys rows)
    ==> lh_prepared (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_PACK_ORDER) THEN
  MATCH_MP_TAC LH_PREPARE_LAYER THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LH_FRESH_BATCH; LH_GENERATED_MEMBER; distinctness "lh_item";
                injectivity "lh_item"; LH_FRESH_ONE] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_PACK_OK]) THEN
    REWRITE_TAC[LH_FRESH] THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    SUBGOAL_THEN `MEM c (peers:num list)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEM_EL THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    REWRITE_TAC[LH_READ_BATCH; LH_GENERATED_MEMBER; distinctness "lh_item";
                injectivity "lh_item"] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LH_READS_MONO THEN EXISTS_TAC `lh_vocab e` THEN
    REWRITE_TAC[LH_VOCAB_APPEND] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE (RAND_CONV) [LH_STORED_SIG] o SPEC `i:num`) THEN ASM_REWRITE_TAC[LH_STORED_SIG;
      LET_DEF; LET_END_DEF; LH_FORM; LH_TYPE_EQ] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> FIRST_ASSUM(fun eq ->
      MATCH_ACCEPT_TAC (CONJUNCT1(MATCH_MP LH_EQUATION_KEYS (CONJ th eq)))));
    MATCH_MP_TAC LH_REGISTER_APPEND THEN
    REWRITE_TAC[LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM; LH_GENERATED_MEMBER;
                distinctness "lh_item"] THEN ASM_MESON_TAC[LH_PREPARED]]);;

let LH_CHECKED_ROW_READS = prove
 (`!e n r cap ps vs v peers z row.
    lh_prepared e /\ lh_row_check e n r cap ps vs v peers z row ==>
    lh_reads (lh_vocab e) (lh_from_list (list_of_seq r n))
      (lh_row_body (lh_formals n) vs peers z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_ROW_INPUT_SCOPE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_ROW_CHECK]) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_HAS] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`n:num`;`r:num->num`;`cap:num`;
    `APPEND (lh_shared ps vs v)
       (lh_tren (\i. lh_width vs + i) (lh_fields (lh_row_ctor vs z)))`;
    `lh_row_body (lh_formals n) vs peers z`;`lh_row_body (lh_formals n) vs peers z`;
    `lh_method_result vs z (lh_width vs) 0`] LH_SUPPORTED_LAW) THEN
  ASM_REWRITE_TAC[LH_SUPPORTED] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS];
    ASM_MESON_TAC[LH_KEY_READS]]);;

let LH_GENERATED_VOCAB = prove
 (`!e r n ps vs v peers z.
    z IN lh_vocab (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))
    ==> z IN lh_vocab e \/
        ?i. i < LENGTH vs /\ z = lh_global (EL i peers) (list_of_seq r n)`,
  REWRITE_TAC[LH_VOCAB; IN_ELIM_THM; LH_PRESENT_EXISTS; LH_PERMIT; MEM_APPEND;
    LH_GRANT_ITEM; LH_GENERATED_MEMBER; injectivity "lh_item"; distinctness "lh_item"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_GENERATED_PUBLISHED = prove
 (`!e r n ps vs v peers tys rows.
    LENGTH peers = LENGTH vs ==>
    lh_vocab (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers))) SUBSET
    lh_vocab (APPEND e (lh_permit r (lh_publish vs (lh_peers n v peers tys rows))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SUBSET] THEN
  GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC o MATCH_MP LH_GENERATED_VOCAB) THENL
   [ASM_MESON_TAC[LH_VOCAB_APPEND; SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_VOCAB; IN_ELIM_THM] THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`EL i (peers:num list)`;`list_of_seq (r:num->num) n`] THEN
  REWRITE_TAC[LH_PERMIT; MEM_APPEND] THEN DISJ1_TAC THEN
  DISJ2_TAC THEN DISJ2_TAC THEN REWRITE_TAC[LH_GRANT_ITEM] THEN
  MAP_EVERY EXISTS_TAC [`EL i (peers:num list)`;`n:num`;
    `lh_close (FST (EL i (tys:(lh_entry list#lh_term)list))) (SND (EL i tys))`] THEN
  REWRITE_TAC[LH_PUBLISH; MEM_APPEND; LH_STORED_SIGS; MEM_MAP; LH_MEM_ENUM] THEN
  DISJ1_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]);;
