let LH_CORE_HANDLER = new_definition
 `lh_core_handler (k:num->A->bool) = lh_block_handler k (\e w a. w)`;;

let LH_CORE_ADVANCE = prove
 (`!k:num->A->bool raw limit l a.
    let handler = lh_core_handler k in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\ (lh_plain_record a \/ lh_inductive_record a)
    ==> lh_realized_prefix k raw handler limit (APPEND l [a])`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_ORDINARY];
    MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
      `\e:lh_item list. \w:lh_symbol->A list->A. \a:lh_tx#lh_item list#(lh_item list)list. w`;
      `limit:num`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;`a:lh_tx#lh_item list#(lh_item list)list`]
      LH_INDUCTIVE_ADVANCE) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF; GSYM LH_CORE_HANDLER; LH_AGREES_REFL] THEN MESON_TAC[]]);;

let LH_CORE_RUN = prove
 (`!l k:num->A->bool raw limit xs.
    let handler = lh_core_handler k in
    let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
    lh_realized_prefix k raw handler limit xs /\ lh_program lh_catalog limit e l /\
    lh_ax k raw handler e w l /\ ALL (\a. lh_plain_record a \/ lh_inductive_record a) l
    ==> lh_realized_prefix k raw handler limit (APPEND xs l)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_PROGRAM; LH_AX; ALL; APPEND_NIL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`limit:num`;
    `xs:(lh_tx#lh_item list#(lh_item list)list)list`;`h:lh_tx#lh_item list#(lh_item list)list`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_CORE_ADVANCE)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`limit:num`;
    `APPEND xs [h:lh_tx#lh_item list#(lh_item list)list]`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_PREFIX_TABLE]) THEN
  ASM_REWRITE_TAC[LH_PREFIX_TABLE;LH_FOLD_APPEND;LH_PROGRAM_APPEND;LH_BUILD;LH_RECORD_RUN;
    GSYM APPEND_ASSOC; APPEND]);;

let LH_REALIZED_ELIM = prove
 (`!k:num->A->bool raw next limit l.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l
    ==> lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
        lh_predicate_complete k w e /\
        (!u m r cap. lh_agrees (lh_vocab e) w u ==>
           lh_installed_nodes k u e e m r cap /\ lh_installed_peers k u e m r cap) /\
        (!m r cap g x y t. lh_derives e m r cap (lh_eq g x y t) ==> lh_holds k w r g x y t)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_HERE)) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
      `lh_with_ctors (k:num->A->bool) (lh_with_peers k raw next)`;`limit:num`;
      `l:(lh_tx#lh_item list#(lh_item list)list)list`] LH_PREDICATES_FROM_PREFIXES) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM (SPEC_ALL LH_BLOCK_HANDLER_AT)] THEN
    ASM_MESON_TAC[LH_REALIZED_PREFIX];
    REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC LH_SCOPE_NODES THEN
      EXISTS_TAC `lh_prefix_table (k:num->A->bool) raw (lh_block_handler k next) l` THEN
      ASM_REWRITE_TAC[LH_STATIC]; FIRST_ASSUM(MP_TAC o SPECL [`m:num`;`r:num->num`;`cap:num`] o GEN_REWRITE_RULE I [LH_PRIOR_USES]) THEN
      DISCH_THEN(MP_TAC o SPEC `u:lh_symbol->A list->A` o CONJUNCT2) THEN ASM_SIMP_TAC[]];
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_RELATIVE THEN
    MAP_EVERY EXISTS_TAC [`lh_record_run [] l`;`m:num`;`cap:num`] THEN ASM_MESON_TAC[LH_LIVE]]);;

let LH_CORE_HISTORY_SOUND = prove
 (`!k:num->A->bool raw limit l.
    let handler = lh_core_handler k in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ax k raw handler [] (lh_initial k) l /\
    ALL (\a. lh_plain_record a \/ lh_inductive_record a) l
    ==> lh_realized_prefix k raw handler limit l /\ lh_live k e w /\
        lh_predicate_complete k w e /\
        (!m r cap g x y t. lh_derives e m r cap (lh_eq g x y t) ==> lh_holds k w r g x y t) /\
        (!xs ys. l = APPEND xs ys ==>
          lh_realized_prefix k raw handler limit xs /\
          lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs) w)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`k:num->A->bool`;`raw:lh_symbol->A`;
    `limit:num`;`[]:(lh_tx#lh_item list#(lh_item list)list)list`] LH_CORE_RUN) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_RECORD_RUN; APPEND] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[LH_REALIZED_PREFIX] THEN MATCH_MP_TAC LH_INITIAL_PREFIX_FACTS THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[LH_PREFIX_TABLE;LH_BUILD]]; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_ELIM) o
    REWRITE_RULE[LH_CORE_HANDLER]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[GSYM LH_CORE_HANDLER])) THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_REALIZED_EARLIER]; ASM_MESON_TAC[LH_REALIZED_PREFIX;LH_READY_PREFIX]]);;
