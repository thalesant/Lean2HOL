let LH_LOCATE_CONTRIBUTION = prove
 (`!l e t.
    MEM t (lh_record_run e l)
    ==> MEM t e \/
        ?xs a ys. l = APPEND xs (CONS a ys) /\ MEM t (lh_contribution a)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_RECORD_RUN] THENL [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (DISJ_CASES_THEN ASSUME_TAC) STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[]; DISJ2_TAC THEN EXISTS_TAC `[]:(lh_tx#lh_item list#(lh_item list)list)list`;
    DISJ2_TAC THEN EXISTS_TAC `CONS (h:lh_tx#lh_item list#(lh_item list)list) xs`] THEN
  REWRITE_TAC[APPEND] THEN ASM_MESON_TAC[]);;

let LH_GROUP_TX = prove
 (`!tx e s cap items n v vs peers rows.
    lh_transaction lh_catalog e s cap tx (APPEND e items) /\
    MEM (lh_group n v vs peers rows) items ==>
    ?m fs ks hits wide packs tys rs.
      tx = lh_inductives m fs ks hits wide vs packs /\ MEM (lh_peers n v peers tys rs) packs`,
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; APPEND_LCANCEL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MESON_TAC[LH_BODY_ITEMS; MEM; distinctness "lh_item"];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_INSTALL_SPLIT) THEN
    ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT; LH_SKELETON_ITEMS;
       distinctness "lh_item"] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:lh_pack` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `p:lh_pack` (cases "lh_pack")) THEN
    DISCH_THEN(REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [LH_PUBLISH]) THEN
    REWRITE_TAC[MEM_APPEND; LH_STORED_SIGS; MEM_MAP; distinctness "lh_item";
      MEM; injectivity "lh_item"] THEN ASM_MESON_TAC[];
    REWRITE_TAC[LH_DESIGNATE; APPEND_LCANCEL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    STRIP_TAC THEN ASM_MESON_TAC[LH_ROLE_ITEMS; distinctness "lh_item"];
    MESON_TAC[LH_BODY_ITEMS; MEM; distinctness "lh_item"]]);;

let LH_RECORD_GROUP = prove
 (`!bound e a n v vs peers rows.
    lh_step_check lh_catalog bound e a /\ MEM (lh_group n v vs peers rows) (lh_contribution a)
    ==> ?m fs ks hits wide packs tys rs.
      FST a = lh_inductives m fs ks hits wide vs packs /\ MEM (lh_peers n v peers tys rs) packs`,
  MESON_TAC[LH_RECORD_ITEMS; distinctness "lh_item"; LH_BACKING_EXISTS; LH_BACKS; LH_GROUP_TX]);;

let LH_SUPPLIED_ROW_READS = prove
 (`!k:num->A->bool w earlier bound m r cap d n v vs peers bodies i us ps ls js x t z.
    let old = lh_record_run [] earlier and row = lh_row_body (lh_formals n) vs peers z in
    lh_program lh_catalog bound [] earlier /\ ~MEM lh_templates old /\
    lh_peer_at old m r cap n v vs peers bodies i us ps ls js /\
    lh_supplied_prefix k w old m r cap d (EL i peers) us (lh_recur_args ps ls js x) t /\
    z < LENGTH (lh_rows vs)
    ==> lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs z))) row /\
        lh_uscope n row /\ lh_reads (lh_vocab old) (lh_from_list (MAP (lh_leval r) us)) row`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_LOCATE_CONTRIBUTION o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PEER_AT]) THEN
  REWRITE_TAC[MEM] THEN DISCH_THEN(X_CHOOSE_THEN `pre:(lh_tx#lh_item list#(lh_item list)list)list`
    (X_CHOOSE_THEN `a:lh_tx#lh_item list#(lh_item list)list`
    (X_CHOOSE_THEN `post:(lh_tx#lh_item list#(lh_item list)list)list`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h -> STRIP_ASSUME_TAC (MATCH_MP LH_RECORD_GROUP (CONJ th h)))) THEN
  SUBGOAL_THEN `lh_prepared (lh_record_out (lh_record_run [] pre) a) /\
                lh_indexed (lh_record_out (lh_record_run [] pre) a)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_RECORD_STEP; LH_TX_CHAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_peer_at (lh_record_out (lh_record_run [] pre) a) m r cap n v vs peers bodies i us ps ls js`
    ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_PEER_AT]) THEN
    ASM_REWRITE_TAC[LH_PEER_AT; LH_OUT_CONTRIBUTION; MEM_APPEND] THEN MESON_TAC[]; ALL_TAC] THEN
  let pre = `pre:(lh_tx#lh_item list#(lh_item list)list)list` and e = `lh_record_run [] pre`
  and a = `a:lh_tx#lh_item list#(lh_item list)list` and post = `post:(lh_tx#lh_item list#(lh_item list)list)list`
  and tx = [`m':num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`n:num`;`v:lh_level`;
    `peers:num list`;`tys:(lh_entry list#lh_term)list`;`rs:(num#num#num#lh_shape list#lh_term)list`] in
  MP_TAC(ISPECL ([`k:num->A->bool`;`w:lh_symbol->A list->A`;`bound:num`;e;a] @ tx @
    [`m:num`;`r:num->num`;`cap:num`;`d:num->A`;`us:lh_level list`;`ps:lh_term list`;
     `ls:lh_term list`;`bodies:lh_term list`]) (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PEER_BACKING)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER];
      MAP_EVERY EXISTS_TAC [`i:num`;`js:lh_term list`;`x:lh_term`;`t:lh_term`] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC LH_OLD_SUPPLIES THEN
        EXISTS_TAC `lh_record_run [] (APPEND pre (CONS a post))` THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_PEER_NAMES_AT]]];
    DISCH_THEN(X_CHOOSE_THEN `s:num->num` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(MP_TAC o SPECL ([pre;a;post;`s:num->num`] @ tx @ [`z:num`]) o
    CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_HISTORY_NOTE_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let LH_CALL_ROW_READS = prove
 (`!k:num->A->bool w earlier bound e m r cap p g d n v vs peers rows i us ps ls js a out z.
    let old = lh_record_run [] earlier and row = lh_row_body (lh_formals n) vs peers z in
    lh_program lh_catalog bound [] earlier /\ lh_register old /\ lh_indexed old /\ lh_static old e /\
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\
    lh_peer_at e m r cap n v vs peers rows i us ps ls js /\
    lh_prefix e m r cap p g (EL i peers) us (lh_recur_args ps ls js a) out /\
    z < LENGTH (lh_rows vs)
    ==> lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs z))) row /\
        lh_uscope n row /\ lh_reads (lh_vocab old) (lh_from_list (MAP (lh_leval r) us)) row`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_peer_at (lh_record_run [] earlier) m r cap n v vs peers rows i us ps ls js`
    ASSUME_TAC THENL [ASM_MESON_TAC[LH_STATIC_PEER]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_named (lh_record_run [] earlier) (EL i peers)`
    ASSUME_TAC THENL [ASM_MESON_TAC[LH_PEER_NAMES_AT]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_supplied_prefix (k:num->A->bool) w e m r cap d (EL i peers) us
    (lh_recur_args ps ls js a) out` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_TYPED_PREFIX_VALUES THEN MAP_EVERY EXISTS_TAC [`p:lh_goal->bool`;`g:lh_entry list`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `earlier:(lh_tx#lh_item list#(lh_item list)list)list`;`bound:num`;`m:num`;`r:num->num`;
    `cap:num`;`d:num->A`;`n:num`;`v:lh_level`;`vs:lh_view list`;`peers:num list`;
    `rows:lh_term list`;`i:num`;`us:lh_level list`;`ps:lh_term list`;`ls:lh_term list`;
    `js:lh_term list`;`a:lh_term`;`out:lh_term`;`z:num`] LH_SUPPLIED_ROW_READS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[LH_REGISTER]; ASM_MESON_TAC[LH_SUPPLIED_PREFIX; LH_STATIC]];
    REWRITE_TAC[]]);;

let LH_TRANSFER_ROW_NOTES = prove
 (`!k:num->A->bool u w r us N J P G S row.
    lh_agrees S u w /\ (!z. z IN S ==> G z = P z) /\
    lh_reads S (lh_from_list (MAP (lh_leval r) us)) row
    ==> !d h xs fs.
      lh_row_notes k u r N J P d h (lh_inst (lh_actuals us) row) xs fs =
      lh_row_notes k w r N J G d h (lh_inst (lh_actuals us) row) xs fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_ROW_NOTES; LH_NOTES_INST; GSYM LH_RESOLVE_LEVELS] THEN
  MP_TAC(ISPECL [`S:lh_symbol->bool`;`k:num->A->bool`;`u:lh_symbol->A list->A`;
    `w:lh_symbol->A list->A`;`lh_from_list (MAP (lh_leval r) us)`;`N:A->bool`;`J:num->num`;
    `J:num->num`;`P:lh_symbol->A lh_note->bool`;`G:lh_symbol->A lh_note->bool`] LH_NOTES_AGREE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(MP_TAC o SPEC `row:lh_term`) THEN ASM_SIMP_TAC[]]);;
