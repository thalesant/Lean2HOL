(* Use the stored signature in both directions. Actual arguments can be variables
   with arbitrary semantic values supplied by the caller. *)
let LH_SUPPLIED_COMPUTATION = prove
 (`!k:num->A->bool w e m r cap u n l vs peers bodies i us ps ls js j idx a c s vs' qs xs
     z carrier ca b t' ra.
    let ev = lh_eval k w r u in
    lh_installed_peers k w e m r cap /\
    lh_peer_at e m r cap n l vs peers bodies i us ps ls js /\
    ra = lh_recur_args ps ls js z /\
    lh_supplied_prefix k w e m r cap u (EL i peers) us ra t' /\
    lh_row_at vs i j idx /\ a = EL i vs /\ c = lh_row_ctor vs j /\
    s = lh_actuals us /\ ALL2 lh_lequiv vs' (MAP (lh_lsub s) (lh_levels a)) /\
    MAP ev qs = MAP ev (MAP (lh_open_many ps o lh_inst s) (lh_fixed_args a)) /\
    LENGTH xs = LENGTH (lh_fields c) /\
    MAP ev js = MAP ev (MAP (lh_open_many (APPEND ps xs) o lh_inst s) (lh_results c)) /\
    carrier = lh_call (lh_name (lh_owner a)) vs' (APPEND qs js) /\
    ca = APPEND qs xs /\ z = lh_call (lh_cname c) vs' ca /\
    lh_supplied_prefix k w e m r cap u (lh_cname c) vs' ca b /\
    ev z IN lh_el k (ev carrier)
    ==> ev (lh_call (EL i peers) us ra) =
        lh_run_args k (ev (EL (LENGTH (lh_rows vs) - SUC j) (REVERSE ls)))
          (APPEND (MAP ev xs) (MAP ev (lh_row_args vs peers n j ps ls xs us)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[LH_INSTALLED_PEERS; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o SPECL [`u:num->A`;`n:num`;`l:lh_level`;`vs:lh_view list`;
    `peers:num list`;`bodies:lh_term list`;`us:lh_level list`;`ps:lh_term list`;`ls:lh_term list`]) THEN
  ANTS_TAC THENL
   [MAP_EVERY EXISTS_TAC [`i:num`;`js:lh_term list`;`z:lh_term`;`t':lh_term`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(itlist X_CHOOSE_THEN
    [`v:(num->A)->lh_term->A`;`d:num->A`;`cs:num->bool`;`rows:num->lh_slot list`;
     `owner:num->num`;`result:num->lh_term list`;`node:A->(A->A)->A`;
     `mot:(num#A list)#A->A->bool`;`methods:num->A`]
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "peer") (LABEL_TAC "row"))))) THEN
  REMOVE_THEN "peer" (MP_TAC o SPECL [`i:num`;`js:lh_term list`;`z:lh_term`;
    `ra:lh_term list`;`t':lh_term`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC] THEN
  REMOVE_THEN "row" (MP_TAC o SPECL
    [`i:num`;`js:lh_term list`;`j:num`;`a:lh_view`;`c:lh_ctor`;`s:num->lh_level`;
     `vs':lh_level list`;`qs:lh_term list`;`xs:lh_term list`;`z:lh_term`;
     `carrier:lh_term`;`ca:lh_term list`;`b:lh_term`;`idx:num`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `lh_eval (k:num->A->bool) w r u (lh_open_many (APPEND ps (APPEND ls xs))
    (lh_inst (lh_actuals us) (lh_row_body (lh_formals n) vs peers j)))` THEN
  CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC LH_EVAL_ROW THEN ASM_MESON_TAC[LH_ROW_AT;LH_PEER_AT]] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PEER_EQUATION) THEN
  MAP_EVERY EXISTS_TAC [`vs:lh_view list`;`peers:num list`;`n:num`;`i:num`;`j:num`;
    `ps:lh_term list`;`ls:lh_term list`;`js:lh_term list`;`xs:lh_term list`;`us:lh_level list`;
    `z:lh_term`;`z:lh_term`;`v:(num->A)->lh_term->A`;`d:num->A`;`cs:num->bool`;
    `rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;`node:A->(A->A)->A`;
    `mot:(num#A list)#A->A->bool`;`methods:num->A`;`shape:A`;`f:A->A`] THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; ASM_MESON_TAC[LH_ROW_AT; LH_PEER_AT]]);;

let LH_SUPPLY_STORED = prove
 (`!k:num->A->bool y e rho cap ps vs l i pair w r u us args d.
    oc_sizes k /\ lh_live k e y /\ lh_agrees (lh_vocab e) y w /\
    lh_stored_sig ps vs l rho cap (lh_derives e (LENGTH us) rho cap) i pair /\
    list_of_seq rho (LENGTH us) = MAP (lh_leval r) us /\
    LENGTH args = LENGTH (lh_peer_tel ps vs l i) /\
    lh_walk_fields k y rho (\j. lh_star k) (lh_peer_tel ps vs l i)
              (MAP (lh_eval k w r u) args) d
    ==> ?t. lh_supplied k w r u (lh_inst (lh_actuals us) (lh_close (FST pair) (SND pair))) args t`,
  REWRITE_TAC[LH_STORED_SIG; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_known e rho (lh_derives e (LENGTH (us:lh_level list)) rho cap)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE; LH_DERIVATION_SUPPORT; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS];
    ALL_TAC] THEN
  UNDISCH_TAC `lh_form rho cap (lh_derives e (LENGTH (us:lh_level list)) rho cap) []
    (lh_close (FST pair) (SND pair))` THEN
  REWRITE_TAC[LH_FORM; LH_TYPE_EQ] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ALL; LH_SCOPED; LENGTH] o MATCH_MP LH_EQ_SUPPORT) THEN
  EXISTS_TAC `lh_open_many args (lh_inst (lh_actuals us) (SND (pair:lh_entry list#lh_term)))` THEN
  MP_TAC(ISPECL [`FST(pair:lh_entry list#lh_term)`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`r:num->num`;`rho:num->num`;`u:num->A`;
    `\i:num. lh_star (k:num->A->bool)`;`us:lh_level list`;`lh_vocab e`;
    `SND(pair:lh_entry list#lh_term)`;`args:lh_term list`;`lh_open_many args (lh_inst (lh_actuals us) (SND (pair:lh_entry list#lh_term)))`] LH_SUPPLIED_WALK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_ALIGN_BINDERS; LH_ALIGN_ARITY; LH_KNOWN_EQ];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  EXISTS_TAC `d:num->A` THEN
  MP_TAC(ISPECL [`lh_peer_tel ps vs l i`;`k:num->A->bool`;`y:lh_symbol->A list->A`;
    `e:lh_item list`;`LENGTH(us:lh_level list)`;`rho:num->num`;`cap:num`;`[]:lh_entry list`;
    `FST(pair:lh_entry list#lh_term)`;`\i:num. lh_star (k:num->A->bool)`;
    `MAP (lh_eval (k:num->A->bool) w r u) args`;`d:num->A`] LH_ALIGN_WALK) THEN
  ASM_REWRITE_TAC[LH_FITS_EMPTY] THEN ASM_MESON_TAC[LH_LIVE]);;
