(* The invariant remembers precisely which prefix produced both arguments. *)
let LH_CONCRETE_HANDLER = new_definition
 `lh_concrete_handler (k:num->A->bool) = lh_block_handler k (lh_combined_update k)`;;

let LH_HISTORY_INV = new_definition
 `lh_history_inv (k:num->A->bool) raw cap xs e w <=>
    e = lh_record_run [] xs /\ w = lh_prefix_table k raw (lh_concrete_handler k) xs /\
    lh_arithmetic_prefix k raw (lh_concrete_handler k) cap xs`;;

let LH_HISTORY_ALL_USES = prove
 (`!k:num->A->bool raw cap xs a.
    let h = lh_concrete_handler k in
    let e = lh_record_run [] xs and w = lh_prefix_table k raw h xs in
    lh_arithmetic_prefix k raw h cap (APPEND xs [a]) /\ lh_live k e w /\
    ~lh_plain_record a
    ==> lh_extension_data k e w (lh_record_out e a) (lh_advance k raw h e w a)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_ARITHMETIC_PREFIX;LH_REALIZED_PREFIX;
              LH_PREFIX_READY;LH_REMAINING_APPEND;LH_REMAINING;LH_PREFIX_TABLE] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_CONCRETE_PRESERVATION = prove
 (`!k:num->A->bool raw cap. oc_sizes k
    ==> lh_preserves_history k (lh_concrete_handler k) raw cap (lh_history_inv k raw cap)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_PRESERVES_HISTORY;LH_HISTORY_INV;LET_DEF;LET_END_DEF] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LH_ARITHMETIC_EMPTY;LH_RECORD_RUN;LH_PREFIX_TABLE;LH_BUILD]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `lh_arithmetic_prefix (k:num->A->bool) raw (lh_concrete_handler k)
      cap (APPEND xs [a])` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_CONCRETE_HANDLER]) THEN
    REWRITE_TAC[LH_CONCRETE_HANDLER] THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_COMBINED_ADVANCE) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[LH_PREFIX_TABLE;LH_PROGRAM_APPEND;LH_RECORD_RUN;LH_FOLD_APPEND;LH_BUILD]] THEN
  DISCH_TAC THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF;LH_PREFIX_TABLE] LH_HISTORY_ALL_USES) THEN
  EXISTS_TAC `cap:num` THEN RULE_ASSUM_TAC(REWRITE_RULE[LH_PREFIX_TABLE]) THEN ASM_REWRITE_TAC[]);;

let LH_HISTORY_FACTS = prove
 (`!k:num->A->bool raw cap l.
    let h = lh_concrete_handler k in
    oc_sizes k /\ lh_program lh_catalog cap [] l /\ lh_ax k raw h [] (lh_initial k) l
    ==> lh_remaining k raw h [] (lh_initial k) l /\
        (!xs ys. l = APPEND xs ys ==>
          let e = lh_record_run [] xs and w = lh_prefix_table k raw h xs in
          lh_history_inv k raw cap xs e w /\ lh_agrees (lh_vocab e) w (lh_prefix_table k raw h l))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LH_INVARIANT_RUN THEN MAP_EVERY EXISTS_TAC [`cap:num`;
      `lh_history_inv (k:num->A->bool) raw cap`;`[]:(lh_tx#lh_item list#(lh_item list)list)list`] THEN
    ASM_SIMP_TAC[LH_CONCRETE_PRESERVATION;LH_HISTORY_INV;LH_RECORD_RUN;LH_PREFIX_TABLE;
                 LH_BUILD;LH_LIVE_EMPTY;LH_INDEXED;MEM;LH_ARITHMETIC_EMPTY];
    REWRITE_TAC[LH_HISTORY_INV;LH_CONCRETE_HANDLER] THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`cap:num`;
                   `l:(lh_tx#lh_item list#(lh_item list)list)list`]
      (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_COMBINED_HISTORY_SOUND)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_CONCRETE_HANDLER]) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let LH_HISTORY_INV_ELIM = prove
 (`!k:num->A->bool raw cap xs e w. lh_history_inv k raw cap xs e w
    ==> oc_sizes k /\ lh_program lh_catalog cap [] xs /\ e = lh_record_run [] xs /\
        w = lh_prefix_table k raw (lh_concrete_handler k) xs /\
        lh_realized_prefix k raw (lh_concrete_handler k) cap xs /\
        lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\ lh_prior_uses k w e /\
        lh_has_arithmetic k w e /\ lh_predicate_complete k w e /\
        (!u m r b. lh_agrees (lh_vocab e) w u ==>
           lh_installed_nodes k u e e m r b /\ lh_installed_peers k u e m r b) /\
        (!m r b g x y t. lh_derives e m r b (lh_eq g x y t) ==> lh_holds k w r g x y t)`,
  REWRITE_TAC[LH_HISTORY_INV;LH_ARITHMETIC_PREFIX;LH_CONCRETE_HANDLER] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_REALIZED_PREFIX;LH_PREFIX_READY];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_REALIZED_PREFIX;LH_PREFIX_READY];ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_ELIM)) THEN
  MESON_TAC[]);;

(* The same archive serves every assignment of the postulates and every
   later source derivation. No invariant or handler is input to this theorem. *)
let LH_ADMITTED_SOUND = prove
 (`!k:num->A->bool. oc_sizes k
    ==> !ds r cap e. lh_admitted lh_catalog r cap ds e
    ==> ?l. lh_archive lh_catalog r cap [] ds l /\ lh_program lh_catalog cap [] l /\
       e = lh_record_run [] l /\
       (!raw. lh_ax k raw (lh_concrete_handler k) [] (lh_initial k) l ==>
         let w = lh_prefix_table k raw (lh_concrete_handler k) l in
         lh_history_inv k raw cap l e w /\ lh_live k e w /\
         (!m s b g x y t. lh_derives e m s b (lh_eq g x y t) ==> lh_holds k w s g x y t) /\
         (!xs ys. l = APPEND xs ys ==>
            let u = lh_prefix_table k raw (lh_concrete_handler k) xs in
            lh_history_inv k raw cap xs (lh_record_run [] xs) u /\
            lh_agrees (lh_vocab (lh_record_run [] xs)) u w))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_concrete_handler (k:num->A->bool)`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_INTERFACE)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_CONCRETE_PRESERVATION]; ALL_TAC] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP p)) THEN
  EXISTS_TAC `l:(lh_tx#lh_item list#(lh_item list)list)list` THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`cap:num`;
                 `l:(lh_tx#lh_item list#(lh_item list)list)list`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_FACTS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(fun p -> ASSUME_TAC p THEN MP_TAC (SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;
               `[]:(lh_tx#lh_item list#(lh_item list)list)list`] p)) THEN
  REWRITE_TAC[APPEND_NIL] THEN DISCH_THEN(MP_TAC o MATCH_MP LH_HISTORY_INV_ELIM o CONJUNCT1) THEN
  ASM_MESON_TAC[APPEND_NIL]);;
