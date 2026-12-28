(* A skeleton adds a block but no peer groups. Both peer clauses
   use the old group even when the supplied arguments use new names. *)
let LH_OLD_SUPPLIES = prove
 (`!k:num->A->bool w e out m r cap d c us xs t.
    lh_same_keys e out /\ ~MEM lh_templates out /\ lh_named e c /\
    lh_supplied_prefix k w out m r cap d c us xs t
    ==> lh_supplied_prefix k w e m r cap d c us xs t`,
  MESON_TAC[LH_PUBLIC_SUPPLIED]);;

let LH_OLD_GROUP = prove
 (`!k:num->A->bool w e out m r cap.
    lh_register e /\ lh_indexed e /\ lh_same_keys e out /\ ~MEM lh_templates out /\
    lh_installed_peers k w e m r cap /\
    (!n l vs peers bodies. MEM (lh_group n l vs peers bodies) out ==>
                           MEM (lh_group n l vs peers bodies) e)
    ==> lh_installed_peers k w out m r cap`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n l vs peers bodies i us ps ls js.
      lh_peer_at out m r cap n l vs peers bodies i us ps ls js
      ==> lh_peer_at e m r cap n l vs peers bodies i us ps ls js`
    (LABEL_TAC "peer") THENL [REWRITE_TAC[LH_PEER_AT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ASSUME `lh_installed_peers (k:num->A->bool) w e m r cap`) THEN
  REWRITE_TAC[LH_INSTALLED_PEERS; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(LABEL_TAC "old") THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "old" (MP_TAC o SPECL [`u:num->A`;`n:num`;`l:lh_level`;
    `vs:lh_view list`;`peers:num list`;`bodies:lh_term list`;`us:lh_level list`;
    `ps:lh_term list`;`ls:lh_term list`]) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `js:lh_term list`
      (X_CHOOSE_THEN `z:lh_term` (X_CHOOSE_THEN `t:lh_term` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`i:num`;`js:lh_term list`;`z:lh_term`;`t:lh_term`] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; MATCH_MP_TAC LH_OLD_SUPPLIES THEN
      EXISTS_TAC `out:lh_item list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_PEER_NAMES_AT]];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "major") (LABEL_TAC "row")))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "major" (MP_TAC o SPECL [`i:num`;`js:lh_term list`;`z:lh_term`;
       `ra:lh_term list`;`t:lh_term`]) THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]; MATCH_MP_TAC LH_OLD_SUPPLIES THEN
      EXISTS_TAC `out:lh_item list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_PEER_NAMES_AT]];
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REMOVE_THEN "row" (MP_TAC o SPECL [`i:num`;`js:lh_term list`;`j:num`;`a:lh_view`;
      `c:lh_ctor`;`s:num->lh_level`;`vs':lh_level list`;`qs:lh_term list`;`xs:lh_term list`;
      `z':lh_term`;`carrier:lh_term`;`ca:lh_term list`;`t:lh_term`;`idx:num`]) THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[]; MATCH_MP_TAC LH_OLD_SUPPLIES THEN
      EXISTS_TAC `out:lh_item list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_ROW_NAMED; LH_PEER_AT]]]);;

let LH_UNCHANGED_ROLES = prove
 (`!e out. (!op c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e)
    ==> lh_id_of out = lh_id_of e /\ lh_present out = lh_present e /\
        lh_qmajor out = lh_qmajor e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_id_of out = lh_id_of e /\ lh_present out = lh_present e`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM; LH_ID_OF; LH_PRESENT];
      ASM_REWRITE_TAC[FUN_EQ_THM; LH_QMAJOR]]);;

let LH_OLD_QUOT = prove
 (`!k:num->A->bool w e out m r cap.
    lh_bound_names e /\ lh_same_keys e out /\ ~MEM lh_templates out /\
    (!op c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e) /\
    lh_q_domains k w e m r cap
    ==> lh_q_domains k w out m r cap`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_UNCHANGED_ROLES) THEN
  ASM_REWRITE_TAC[LH_Q_DOMAINS; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`f:lh_term`] LH_QUOT_NAMES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN FIRST_ASSUM(MP_TAC o SPECL [`d:num->A`;`u:lh_level`;`a:lh_term`;
    `rel:lh_term`;`x:lh_term`;`q:lh_term`;`f:lh_term`] o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_Q_DOMAINS]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_OLD_SUPPLIES THEN
    EXISTS_TAC `out:lh_item list` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  (CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC) THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`b:lh_term`;`h:lh_term`;`z:lh_term`;`t:lh_term`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:lh_level`;`b:lh_term`;`l:lh_term`;`h:lh_term`;
      `z:lh_term`;`t:lh_term`])] THEN
  (ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_OLD_SUPPLIES THEN
  EXISTS_TAC `out:lh_item list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let LH_OLD_PRIMITIVES = prove
 (`!k:num->A->bool w y e out m r cap.
    lh_bound_names e /\ lh_same_keys e out /\ ~MEM lh_templates out /\
    (!op c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e) /\
    lh_agrees (lh_vocab e) w y /\ lh_primitives_ready k w e m r cap /\
    lh_q_domains k y e m r cap
    ==> lh_primitives_ready k y out m r cap`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_UNCHANGED_ROLES) THEN
  REWRITE_TAC[LH_PRIMITIVES_READY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_OLD_QUOT THEN EXISTS_TAC `e:lh_item list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [LH_PRIMITIVES_READY]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`en:num->A`;`bt:bool->A`] THEN
  SUBGOAL_THEN `lh_operations (k:num->A->bool) y e en bt /\
     (lh_present e lh_text_roles ==> lh_strings k y e en)` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LH_OPS_AGREE; DISCH_TAC THEN MATCH_MP_TAC LH_TEXT_AGREE] THEN
    MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`lh_vocab e`] THEN
    ASM_SIMP_TAC[LH_PRIM_VOCAB];
    ASM_REWRITE_TAC[LH_OPERATIONS; LH_NUMBERS; LH_BOOLEANS; LH_STRINGS; LH_SCALAR_LIST;
      LH_LIST_AT_CHAR; LH_VAL]]);;

(* Retain these clauses at a prefix. Liveness alone gives scheme laws
   and cannot recover the installed answer of a peer. *)
let LH_PRIOR_USES = new_definition
 `lh_prior_uses (k:num->A->bool) w e <=>
    !m r cap. lh_primitives_ready k w e m r cap /\
      !u. lh_agrees (lh_vocab e) w u ==>
          lh_installed_peers k u e m r cap /\ lh_q_domains k u e m r cap`;;

let LH_PRIOR_EXTENSION = prove
 (`!k:num->A->bool w y e out.
    lh_prepared e /\ lh_indexed e /\ lh_prepared out /\ lh_same_keys e out /\
    lh_vocab e SUBSET lh_vocab out /\ lh_agrees (lh_vocab e) w y /\
    (!op c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e) /\
    (!n l vs peers bodies. MEM (lh_group n l vs peers bodies) out ==>
                           MEM (lh_group n l vs peers bodies) e) /\
    lh_prior_uses k w e
    ==> lh_prior_uses k y out`,
  REWRITE_TAC[LH_PRIOR_USES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `~MEM lh_templates out /\ lh_register e /\ lh_bound_names e`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`;`r:num->num`;`cap:num`]) THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_OLD_PRIMITIVES THEN
    MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`e:lh_item list`] THEN ASM_SIMP_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `lh_agrees (lh_vocab e) (w:lh_symbol->A list->A) u` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET; LH_AGREES]; ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC LH_OLD_GROUP; MATCH_MP_TAC LH_OLD_QUOT] THEN
    EXISTS_TAC `e:lh_item list` THEN ASM_SIMP_TAC[]]);;

let LH_CTOR_EXTENSION = prove
 (`!k:num->A->bool w y e out.
    lh_prepared out /\ lh_indexed out /\ lh_agrees (lh_vocab e) w y /\
    (!j r. lh_export out j /\ ~lh_export e j ==> lh_meets k y r j) /\
    lh_ctor_data k y out /\ lh_prior_uses k y out
    ==> lh_extension_data k e w out y`,
  REWRITE_TAC[LH_EXTENSION_DATA; LH_PRIOR_USES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`u:lh_symbol->A list->A`;
      `out:lh_item list`;`m:num`;`r:num->num`;`b:num`] LH_CTOR_USES) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
