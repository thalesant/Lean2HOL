let LH_BUILTIN_PAGES = prove
 (`!limit e t op c n a b.
    let out = lh_record_out e t in
    lh_step_check lh_catalog limit e t /\ FST t = lh_builtin op c n a b
    ==> lh_fresh e [c] /\ lh_prim_scheme e op n a /\ (!i. ~MEM (lh_roleof op i) e) /\
        (b = lh_postulate \/ ?u. b = lh_open_def u /\ MEM op lh_ops /\ lh_catalog e op c u) /\
        ?ss. !x. MEM x out <=> x = lh_roleof op c \/ MEM x (APPEND e (lh_pages c n a b ss))`,
  SUBGOAL_THEN `!ss op c n a b.
    lh_concat_map (\s. lh_grants s (CONS (lh_sig c n a)
      (CONS (lh_roleof op c) (lh_public_body c n b)))) ss =
    MAP (\s. lh_checked c (list_of_seq s n)) ss` ASSUME_TAC THENL
   [REWRITE_TAC[LH_CONCAT_MAP] THEN LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[ITLIST; MAP] THEN REPEAT GEN_TAC THEN
    SPEC_TAC(`b:lh_body`,`b:lh_body`) THEN MATCH_MP_TAC LH_BODY_INDUCT THEN
    REWRITE_TAC[LH_GRANTS; ITLIST; LH_PUBLIC_BODY; LH_GRANT; LH_FORMAL_KEY; APPEND]; ALL_TAC] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_RECORD_STEP) THEN
  ASM_REWRITE_TAC[LH_EXTEND;ALL;LH_TRANSACTION;APPEND_LCANCEL] THEN
  DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_ORDINARY_OK]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  EXISTS_TAC `CONS (r:num->num) more` THEN
  ASM_REWRITE_TAC[LH_PAGES; MEM_APPEND; MEM] THEN MESON_TAC[]);;

let LH_BUILTIN_SHAPE = prove
 (`!limit e t op c n a b.
    let out = lh_record_out e t in
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b
    ==> lh_prepared out /\ lh_indexed out /\ lh_same_keys e out /\ lh_vocab e SUBSET lh_vocab out /\
        (!ns. ~(lh_global c ns IN lh_vocab e)) /\
        (lh_id_of out op = c) /\ lh_present out [op] /\
        (!p. ~(p = op) ==> (!i. MEM (lh_roleof p i) out <=> MEM (lh_roleof p i) e)) /\
        (!m fs nr. MEM (lh_block m fs nr) out ==> MEM (lh_block m fs nr) e) /\
        (!m l vs ps rs. MEM (lh_group m l vs ps rs) out ==> MEM (lh_group m l vs ps rs) e) /\
        (!j. lh_export out j /\ ~lh_export e j ==>
          ?s. lh_backs e t s /\
              (j = lh_value_req c (list_of_seq s n) a \/
               ?u. b = lh_open_def u /\ j = lh_delta_req c (list_of_seq s n) a u))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
    MP_TAC(MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_PAGES) (CONJ p q)))) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `ss:(num->num)list` (LABEL_TAC "pages")) THEN
  STRIP_ASSUME_TAC (REWRITE_RULE[LH_ORDINARY_ENV] (last(CONJUNCTS
    (SPECL [`c:num`;`n:num`;`a:lh_term`;`b:lh_body`;`ss:(num->num)list`] LH_PAGES_INFO)))) THEN
  SUBGOAL_THEN `!i. MEM (lh_roleof op i) (lh_record_out e t) <=> i = c` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[injectivity "lh_item"; MEM_APPEND]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_TX_CHAIN; LH_RECORD_STEP]; ASM_MESON_TAC[LH_TX_CHAIN; LH_RECORD_STEP];
    ASM_MESON_TAC[LH_KEYS_STEP;LH_RECORD_STEP]; REWRITE_TAC[LH_OUT_CONTRIBUTION; LH_VOCAB_APPEND];
    ASM_MESON_TAC[LH_FRESH_KEY;LH_PREPARED;LH_REGISTER];
    REWRITE_TAC[LH_ID_OF] THEN ASM_REWRITE_TAC[SELECT_REFL];
    ASM_REWRITE_TAC[LH_PRESENT_EXISTS;MEM] THEN MESON_TAC[];
    ASM_REWRITE_TAC[MEM_APPEND; injectivity "lh_item"] THEN MESON_TAC[];
    ASM_REWRITE_TAC[MEM_APPEND; distinctness "lh_item"];
    ASM_REWRITE_TAC[MEM_APPEND; distinctness "lh_item"]; ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_export (APPEND e (lh_pages c n a b ss)) j` ASSUME_TAC THENL
   [UNDISCH_TAC `lh_export (lh_record_out e t) j` THEN
    ASM_REWRITE_TAC[LH_EXPORT; distinctness "lh_item"]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:lh_item list`;`c:num`;`n:num`;`a:lh_term`;`b:lh_body`;`ss:(num->num)list`;
     `j:lh_request`] LH_PAGES_EXPORT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER]; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `MEM (lh_checked c (list_of_seq r n)) (lh_record_out e t)` MP_TAC THENL
   [ASM_REWRITE_TAC[MEM_APPEND;LH_PAGES_INFO; distinctness "lh_item"] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [ASM_MESON_TAC[LH_FRESH_KEY; LH_PREPARED; LH_REGISTER]; ALL_TAC] THEN
  MP_TAC(SPECL [`limit:num`;`e:lh_item list`;`t:lh_tx#lh_item list#(lh_item list)list`;
    `c:num`;`list_of_seq (r:num->num) n`] LH_BACKING_KEY) THEN
  ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN STRIP_TAC THEN
  EXISTS_TAC `s:num->num` THEN ASM_REWRITE_TAC[]);;
