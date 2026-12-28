let LH_DESIGNATE_OUT = prove
 (`!cap e a ks cs.
    lh_step_check lh_catalog cap e a /\ FST a = lh_designation ks cs
    ==> lh_designate e ks cs (lh_record_out e a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LH_RECORD_STEP) THEN
  ASM_REWRITE_TAC[LH_EXTEND; ALL; LH_TRANSACTION] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_concat_map (\s. lh_grants s items) (CONS r more) = []` ASSUME_TAC THENL
   [MATCH_MP_TAC (prove (`!l:A list. ~(?x. MEM x l) ==> l = []`, LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN MESON_TAC[])) THEN
    REWRITE_TAC[LH_ISSUED] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_DESIGNATE]) THEN REWRITE_TAC[APPEND_LCANCEL] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[LH_ROLE_ITEMS; distinctness "lh_item"];
    ASM_REWRITE_TAC[APPEND_NIL]]);;

let LH_DESIGNATE_STABLE = prove
 (`!e out ks cs. lh_designate e ks cs out
    ==> (!n fs nr. MEM (lh_block n fs nr) out ==> MEM (lh_block n fs nr) e) /\
        (!n h vs peers bodies. MEM (lh_group n h vs peers bodies) out ==> MEM (lh_group n h vs peers bodies) e) /\
        (!j. lh_export out j ==> lh_export e j) /\
        (!op. ~MEM op ks ==> (!c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e))`,
  REWRITE_TAC[LH_DESIGNATE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_EXPORT; MEM_APPEND] THEN REPEAT CONJ_TAC THENL
   [MESON_TAC[LH_ROLE_ITEMS; distinctness "lh_item"];
    MESON_TAC[LH_ROLE_ITEMS; distinctness "lh_item"];
    SUBGOAL_THEN `(!c n t. ~MEM (lh_sig c n t) (MAP2 lh_roleof ks cs)) /\
      (!c n t. ~MEM (lh_delta c n t) (MAP2 lh_roleof ks cs)) /\
      (!c ns. ~MEM (lh_checked c ns) (MAP2 lh_roleof ks cs))` STRIP_ASSUME_TAC THENL
     [MESON_TAC[LH_ROLE_ITEMS; distinctness "lh_item"]; ASM_REWRITE_TAC[]];
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_BASE_DATA]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[LH_NAT_ROLES; LH_BOOL_ROLES; MAP2; MEM; injectivity "lh_item"] THEN
    MESON_TAC[]]);;

let LH_ROLE_EXCEPT = prove
 (`!e out ks.
    (!op. ~MEM op ks ==> (!c. MEM (lh_roleof op c) out <=> MEM (lh_roleof op c) e))
    ==> (!op. ~MEM op ks ==> lh_id_of out op = lh_id_of e op) /\
        (!ops. ALL (\op. ~MEM op ks) ops ==> (lh_present out ops <=> lh_present e ops))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[LH_ID_OF];
    REWRITE_TAC[LH_PRESENT_EXISTS; GSYM ALL_MEM] THEN ASM_MESON_TAC[]]);;

let LH_KEEP_QUOT_USE = prove
 (`!k:num->A->bool w e out m r cap.
    lh_bound_names e /\ lh_same_keys e out /\ ~MEM lh_templates out /\
    lh_qmajor out = lh_qmajor e /\
    lh_id_of out lh_r_mk = lh_id_of e lh_r_mk /\
    lh_id_of out lh_r_qind = lh_id_of e lh_r_qind /\
    lh_id_of out lh_r_qlift = lh_id_of e lh_r_qlift /\
    lh_q_domains k w e m r cap
    ==> lh_q_domains k w out m r cap`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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

let LH_DESIGNATE_QUOT = prove
 (`!k:num->A->bool w e out m r cap ks cs.
    lh_bound_names e /\ lh_same_keys e out /\ ~MEM lh_templates out /\
    lh_designate e ks cs out /\ lh_q_domains k w e m r cap
    ==> lh_q_domains k w out m r cap`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_KEEP_QUOT_USE THEN
  EXISTS_TAC `e:lh_item list` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ROLE_EXCEPT o last o CONJUNCTS o
    MATCH_MP LH_DESIGNATE_STABLE) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_DESIGNATE]) THEN
  REWRITE_TAC[LH_BASE_DATA] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_NAT_ROLES; LH_BOOL_ROLES; MEM]) THEN
  ASM_SIMP_TAC[LH_NAT_ROLES; LH_BOOL_ROLES; FUN_EQ_THM; LH_QMAJOR; ALL; distinctness "lh_role"]);;

let LH_HAS_ARITHMETIC = new_definition
 `lh_has_arithmetic (k:num->A->bool) w e <=>
    (lh_present e lh_bool_roles ==> ?bt. lh_booleans k w e bt) /\
    (lh_present e lh_nat_roles ==> ?en bt. lh_operations k w e en bt /\
      (lh_present e lh_text_roles ==> lh_strings k w e en))`;;

let LH_DESIGNATION_USES = prove
 (`!k:num->A->bool w e out v ks cs.
    lh_prepared e /\ lh_indexed e /\ lh_prepared out /\ lh_same_keys e out /\
    lh_vocab e SUBSET lh_vocab out /\ lh_agrees (lh_vocab e) w v /\
    lh_prior_uses k w e /\ lh_designate e ks cs out /\ lh_has_arithmetic k v out
    ==> lh_prior_uses k v out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP LH_DESIGNATE_STABLE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [LH_HAS_ARITHMETIC]) THEN
  SUBGOAL_THEN `~MEM lh_templates out /\ lh_register e /\ lh_bound_names e`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER]; ALL_TAC] THEN
  REWRITE_TAC[LH_PRIOR_USES; LH_PRIMITIVES_READY] THEN REPEAT GEN_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o SPECL [`m:num`;`r:num->num`;`cap:num`] o
    GEN_REWRITE_RULE I [LH_PRIOR_USES]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_DESIGNATE_QUOT THEN MAP_EVERY EXISTS_TAC
      [`e:lh_item list`;`ks:lh_role list`;`cs:num list`] THEN ASM_MESON_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `lh_agrees (lh_vocab e) (w:lh_symbol->A list->A) u` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET; LH_AGREES]; ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC LH_OLD_GROUP THEN EXISTS_TAC `e:lh_item list`;
      MATCH_MP_TAC LH_DESIGNATE_QUOT THEN MAP_EVERY EXISTS_TAC
      [`e:lh_item list`;`ks:lh_role list`;`cs:num list`]] THEN ASM_SIMP_TAC[]]);;

let LH_DESIGNATION_ADVANCE = prove
 (`!k:num->A->bool raw handler limit l a ks cs.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let out = lh_record_out e a and v = lh_advance k raw handler e w a in
    lh_realized_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_designation ks cs /\ lh_agrees (lh_vocab e) w v /\ lh_has_arithmetic k v out
    ==> lh_realized_prefix k raw handler limit (APPEND l [a])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_REALIZED_HERE)) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> ASSUME_TAC(MATCH_MP LH_DESIGNATE_OUT (CONJ p q)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_DESIGNATE_STABLE) THEN
  let e = `lh_record_run [] l` and w = `lh_prefix_table (k:num->A->bool) raw handler l` in
  SUBGOAL_THEN `lh_prepared (lh_record_out (lh_record_run [] l) a) /\
                lh_indexed (lh_record_out (lh_record_run [] l) a) /\
                lh_same_keys (lh_record_run [] l) (lh_record_out (lh_record_run [] l) a) /\
                lh_vocab (lh_record_run [] l) SUBSET lh_vocab (lh_record_out (lh_record_run [] l) a)`
    STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL [ASM_MESON_TAC[LH_TX_CHAIN; LH_RECORD_STEP];
      ASM_MESON_TAC[LH_TX_CHAIN; LH_RECORD_STEP]; ASM_MESON_TAC[LH_KEYS_STEP; LH_RECORD_STEP];
      REWRITE_TAC[LH_OUT_CONTRIBUTION; LH_VOCAB_APPEND]]; ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_REALIZED_ADVANCE) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_REWRITE_TAC[LH_RAW_TEST; distinctness "lh_tx"];
    DISCH_TAC THEN MATCH_MP_TAC LH_CTOR_EXTENSION THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THENL [ASM_MESON_TAC[]; ALL_TAC; ALL_TAC];
    ALL_TAC; ALL_TAC] THEN
  (MATCH_MP_TAC LH_NO_NEW_BLOCKS THEN MAP_EVERY EXISTS_TAC [e;w] THEN ASM_REWRITE_TAC[]
   ORELSE MATCH_MP_TAC LH_DESIGNATION_USES THEN
    MAP_EVERY EXISTS_TAC [w;e;`ks:lh_role list`;`cs:num list`] THEN ASM_REWRITE_TAC[]));;
