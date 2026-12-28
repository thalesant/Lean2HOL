let LH_UNCHANGED_STEP = prove
 (`!k:num->A->bool raw next limit l a.
    let handler = lh_block_handler k next in
    let w = lh_prefix_table k raw handler l and e = lh_record_run [] l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\
    (lh_plain_record a \/ (lh_inductive_record a /\ lh_agrees (lh_vocab e) w (next e w a)))
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [a])`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_ARITHMETIC_PREFIX]) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_ARITHMETIC_KEEP) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_ORDINARY; LH_STATIC];
    FIRST_X_ASSUM STRIP_ASSUME_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[REWRITE_RULE[LET_DEF;LET_END_DEF] LH_INDUCTIVE_ADVANCE];
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_INDUCTIVE_RECORD]) THEN
      ASM_MESON_TAC[LH_BLOCK_ROLES]]]);;

let LH_BEFORE_BUILTINS = new_definition
 `lh_before_builtins a <=>
    lh_plain_record a \/ lh_inductive_record a \/ ?ks cs. FST a = lh_designation ks cs`;;

let LH_ROLE_ADVANCE = prove
 (`!k:num->A->bool raw limit l a.
    let handler = lh_block_handler k (lh_role_update k) in
    let w = lh_prefix_table k raw handler l and e = lh_record_run [] l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\ lh_before_builtins a
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [a])`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_BEFORE_BUILTINS] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_UNCHANGED_STEP) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_UNCHANGED_STEP) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_INDUCTIVE_RECORD]) THEN
    ASM_REWRITE_TAC[LH_ROLE_UPDATE; distinctness "lh_tx"; LH_AGREES_REFL];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_DESIGNATED_STEP) THEN
    MAP_EVERY EXISTS_TAC [`ks:lh_role list`;`cs:num list`] THEN ASM_REWRITE_TAC[]]);;

let LH_ROLE_RUN = prove
 (`!l k:num->A->bool raw limit xs.
    let handler = lh_block_handler k (lh_role_update k) in
    let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
    lh_arithmetic_prefix k raw handler limit xs /\ lh_program lh_catalog limit e l /\
    lh_ax k raw handler e w l /\ ALL lh_before_builtins l
    ==> lh_arithmetic_prefix k raw handler limit (APPEND xs l)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_PROGRAM; LH_AX; ALL; APPEND_NIL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`limit:num`;
    `xs:(lh_tx#lh_item list#(lh_item list)list)list`;`h:lh_tx#lh_item list#(lh_item list)list`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_ROLE_ADVANCE)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`limit:num`;
    `APPEND xs [h:lh_tx#lh_item list#(lh_item list)list]`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_PREFIX_TABLE]) THEN
  ASM_REWRITE_TAC[LH_PREFIX_TABLE;LH_FOLD_APPEND;LH_PROGRAM_APPEND;LH_BUILD;LH_RECORD_RUN;
    GSYM APPEND_ASSOC; APPEND]);;

let LH_ROLE_HISTORY_SOUND = prove
 (`!k:num->A->bool raw limit l.
    let handler = lh_block_handler k (lh_role_update k) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ax k raw handler [] (lh_initial k) l /\
    ALL lh_before_builtins l
    ==> lh_arithmetic_prefix k raw handler limit l /\ lh_live k e w /\
        lh_predicate_complete k w e /\
        (!m r cap g x y t. lh_derives e m r cap (lh_eq g x y t) ==> lh_holds k w r g x y t) /\
        (!xs ys. l = APPEND xs ys ==>
          lh_arithmetic_prefix k raw handler limit xs /\
          lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs) w)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`k:num->A->bool`;`raw:lh_symbol->A`;
    `limit:num`;`[]:(lh_tx#lh_item list#(lh_item list)list)list`] LH_ROLE_RUN) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_RECORD_RUN; APPEND] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC LH_ARITHMETIC_EMPTY THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[LH_PREFIX_TABLE;LH_BUILD]]; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_ELIM) o
    CONJUNCT1 o GEN_REWRITE_RULE I [LH_ARITHMETIC_PREFIX]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_FOLD_APPEND]) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_PROGRAM_APPEND]) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ALL_APPEND]) THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;`k:num->A->bool`;`raw:lh_symbol->A`;
      `limit:num`;`[]:(lh_tx#lh_item list#(lh_item list)list)list`] LH_ROLE_RUN) THEN
    ASM_SIMP_TAC[LET_DEF; LET_END_DEF; LH_RECORD_RUN; APPEND; LH_ARITHMETIC_EMPTY;LH_PREFIX_TABLE;LH_BUILD];
    ASM_MESON_TAC[LH_ARITHMETIC_PREFIX;LH_REALIZED_PREFIX;LH_READY_PREFIX]]);;
