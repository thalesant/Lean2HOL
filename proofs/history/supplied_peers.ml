let LH_STORED_WALK = prove
 (`!k:num->A->bool y e rho cap ps vs l i pair w r u us args t.
    oc_sizes k /\ lh_live k e y /\ lh_agrees (lh_vocab e) y w /\
    lh_stored_sig ps vs l rho cap (lh_derives e (LENGTH us) rho cap) i pair /\
    list_of_seq rho (LENGTH us) = MAP (lh_leval r) us /\
    LENGTH args = LENGTH (lh_peer_tel ps vs l i) /\
    lh_supplied k w r u (lh_inst (lh_actuals us) (lh_close (FST pair) (SND pair))) args t
    ==> ?d. lh_walk_fields k y rho (\j. lh_star k) (lh_peer_tel ps vs l i)
              (MAP (lh_eval k w r u) args) d`,
  REWRITE_TAC[LH_STORED_SIG; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_known e rho (lh_derives e (LENGTH (us:lh_level list)) rho cap)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE; LH_DERIVATION_SUPPORT; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS];
    ALL_TAC] THEN
  UNDISCH_TAC `lh_form rho cap (lh_derives e (LENGTH (us:lh_level list)) rho cap) []
    (lh_close (FST pair) (SND pair))` THEN
  REWRITE_TAC[LH_FORM; LH_TYPE_EQ] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ALL; LH_SCOPED; LENGTH] o MATCH_MP LH_EQ_SUPPORT) THEN
  MP_TAC(ISPECL [`FST(pair:lh_entry list#lh_term)`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`r:num->num`;`rho:num->num`;`u:num->A`;
    `\i:num. lh_star (k:num->A->bool)`;`us:lh_level list`;`lh_vocab e`;
    `SND(pair:lh_entry list#lh_term)`;`args:lh_term list`;`t:lh_term`] LH_SUPPLIED_WALK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_ALIGN_BINDERS; LH_ALIGN_ARITY; LH_KNOWN_EQ];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  EXISTS_TAC `y':num->A` THEN
  MP_TAC(ISPECL [`lh_peer_tel ps vs l i`;`k:num->A->bool`;`y:lh_symbol->A list->A`;
    `e:lh_item list`;`LENGTH(us:lh_level list)`;`rho:num->num`;`cap:num`;`[]:lh_entry list`;
    `FST(pair:lh_entry list#lh_term)`;`\i:num. lh_star (k:num->A->bool)`;
    `MAP (lh_eval (k:num->A->bool) w r u) args`;`y':num->A`] LH_ALIGN_WALK) THEN
  ASM_REWRITE_TAC[LH_FITS_EMPTY] THEN ASM_MESON_TAC[LH_LIVE]);;

let LH_SUPPLIED_PEER_ARGUMENTS = prove
 (`!k:num->A->bool y e rho cap ps vs l i pair w r u us xs ls ix z t.
    let ev = lh_eval k w r u and start = \j. lh_star k in
    let d = lh_row_values start (MAP ev xs) in
    oc_sizes k /\ lh_live k e y /\ lh_agrees (lh_vocab e) y w /\
    lh_stored_sig ps vs l rho cap (lh_derives e (LENGTH us) rho cap) i pair /\
    list_of_seq rho (LENGTH us) = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH ps /\ LENGTH ls = lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs))) /\
    lh_supplied k w r u (lh_inst (lh_actuals us) (lh_close (FST pair) (SND pair)))
      (lh_recur_args xs ls ix z) t
    ==> lh_walk_fields k y rho start (lh_shared ps vs l) (APPEND (MAP ev xs) (MAP ev ls))
          (lh_row_values start (APPEND (MAP ev xs) (MAP ev ls))) /\
        lh_walk_fields k y rho d (lh_indices (lh_spec (EL i vs))) (MAP ev ix)
          (lh_row_values d (MAP ev ix)) /\
        ev z IN lh_el k (lh_public_code k y rho d vs (i,MAP ev ix))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;
    `rho:num->num`;`cap:num`;`ps:lh_entry list`;`vs:lh_view list`;`l:lh_level`;`i:num`;
    `pair:lh_entry list#lh_term`;`w:lh_symbol->A list->A`;`r:num->num`;`u:num->A`;
    `us:lh_level list`;`lh_recur_args xs ls ix z`;`t:lh_term`] LH_STORED_WALK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_RECUR_ARGS; LH_PEER_TEL; LH_SHARED; LH_MAJOR_TEL; LET_DEF;
      LET_END_DEF; LH_EXT; LH_TREN; LH_TSUB_LENGTH; LENGTH_APPEND; LENGTH_MAP;
      LH_ENUM; LENGTH_LIST_OF_SEQ; LENGTH; ADD_ASSOC] THEN REWRITE_TAC[LH_WIDTH; ADD_ASSOC];
    DISCH_THEN(X_CHOOSE_THEN `v:num->A` (MP_TAC o MATCH_MP
      (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PEER_ARGUMENTS)))] THEN
  REWRITE_TAC[LH_RECUR_ARGS; MAP_APPEND; MAP; GSYM APPEND_ASSOC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps':A list` (X_CHOOSE_THEN `ls':A list`
    (X_CHOOSE_THEN `ix':A list` (X_CHOOSE_THEN `z':A` STRIP_ASSUME_TAC)))) THEN
  REPLICATE_TAC 3
   (FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] LH_SAME_CUT)) THEN
    ASM_REWRITE_TAC[LENGTH_MAP; CONS_11] THEN STRIP_TAC) THEN
  ASM_REWRITE_TAC[]);;

let LH_SUPPLIED_PEER = prove
 (`!k:num->A->bool y e rho cap ps vs l i pair w r u us xs ls ix z t
           public m limit peers n bodies pub ans.
    let ev = lh_eval k w r u and start = \j. lh_star k in
    let prefix = APPEND (MAP ev xs) (MAP ev ls) in
    oc_sizes k /\ lh_live k e y /\ lh_agrees (lh_vocab e) y w /\
    lh_peer_at public m r limit n l vs peers bodies i us xs ls ix /\
    lh_supplied_prefix k w public m r limit u (EL i peers) us (lh_recur_args xs ls ix z) t /\
    (!n' b. MEM (lh_sig (EL i peers) n' b) public ==>
            b = lh_close (FST pair) (SND pair)) /\
    lh_stored_sig ps vs l rho cap (lh_derives e n rho cap) i pair /\
    lh_pcount vs = LENGTH ps /\ list_of_seq rho n = MAP (lh_leval r) us /\
    w (lh_global (EL i peers) (list_of_seq rho n)) [] =
      pub (lh_global (EL i peers) (list_of_seq rho n)) [] /\
    lh_legal_peer_calls k y pub rho ps vs l peers (lh_formals n) ans
    ==> lh_walk_fields k y rho start (lh_shared ps vs l) prefix (lh_row_values start prefix) /\
        ev (lh_call (EL i peers) us (lh_recur_args xs ls ix z)) =
          ans (MAP ev xs) (MAP ev ls) ((i,MAP ev ix),ev z)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PEER_AT; LH_ARGUMENTS; LH_SUPPLIED_PREFIX; LH_DECL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;
    `rho:num->num`;`cap:num`;`ps:lh_entry list`;`vs:lh_view list`;`l:lh_level`;`i:num`;
    `pair:lh_entry list#lh_term`;`w:lh_symbol->A list->A`;`r:num->num`;`u:num->A`;
    `us:lh_level list`;`xs:lh_term list`;`ls:lh_term list`;`ix:lh_term list`;
    `z:lh_term`;`t:lh_term`] LH_SUPPLIED_PEER_ARGUMENTS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_LEGAL_PEER_CALLS]) THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`;`MAP (lh_eval (k:num->A->bool) w r u) xs`;
    `MAP (lh_eval (k:num->A->bool) w r u) ls`;`MAP (lh_eval (k:num->A->bool) w r u) ix`;
    `lh_eval (k:num->A->bool) w r u z`]) THEN
  let key = ASSUME `list_of_seq rho n = MAP (lh_leval r) us` in
  RULE_ASSUM_TAC(REWRITE_RULE[key]) THEN
  ASM_REWRITE_TAC[key; LENGTH_MAP; LH_PEER_CALL_AT; FST; SND; LH_FORMAL_KEY; LH_RUN_CALL;
    LH_RECUR_ARGS; MAP_APPEND; MAP; LH_RUN_APPEND; LH_RUN_ARGS]);;
