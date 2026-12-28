let LH_COPY_SPEC = prove
 (`!e m b cap fs ps h ks hits wide vs i.
    lh_expansion e m b cap fs ps h ks hits wide vs /\
    LENGTH fs <= i /\ i < LENGTH vs
    ==> let a = EL i vs in
        lh_spec a = lh_special ps (lh_levels a) (lh_fixed_args a) (lh_owner a)`,
  SUBGOAL_THEN `!xs ys p:lh_family->lh_view->bool.
     ALL2 p xs ys ==> LENGTH ys = LENGTH xs` ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[ALL2; LENGTH; SUC_INJ] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_EXPANSION; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (orig:lh_view list) = LENGTH (fs:lh_family list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `i < LENGTH (fs:lh_family list) + LENGTH (lh_concat_map I copies:lh_view list)`
    ASSUME_TAC THENL [UNDISCH_TAC `i < LENGTH (vs:lh_view list)` THEN ASM_REWRITE_TAC[LENGTH_APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (EL i vs) (lh_concat_map I copies:lh_view list)` MP_TAC THENL
   [ASM_REWRITE_TAC[EL_APPEND; GSYM NOT_LE] THEN MATCH_MP_TAC MEM_EL THEN ASM_ARITH_TAC;
    REWRITE_TAC[LH_MEM_FLAT; I_THM] THEN STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_PAIR_RIGHT o C CONJ (ASSUME `MEM (x:lh_view list) copies`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `key:lh_instance` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `key:lh_instance` (cases "lh_instance")) THEN DISCH_THEN
    (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_COPY_VIEW]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_PAIR_RIGHT o C CONJ (ASSUME `MEM (EL i vs) (x:lh_view list)`)) THEN
  REWRITE_TAC[] THEN DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CHOOSE_THEN SUBST1_TAC))) THEN
  REWRITE_TAC[LH_SPEC; LH_LEVELS; LH_FIXED_ARGS; LH_OWNER]);;

let LH_PACK_COPY = prove
 (`!k:num->A->bool w u y l limit sigs m b cap ps h gs us args f j d r.
    let e = lh_record_run [] l in
    let a = EL j (lh_ctors f) in
    lh_program lh_catalog limit [] l /\ lh_indexed e /\ lh_live k e w /\
    lh_ctor_data k w e /\ lh_same_keys e sigs /\ lh_vocab e SUBSET lh_vocab sigs /\
    lh_agrees (lh_vocab e) w u /\ lh_agrees (lh_vocab sigs) u y /\
    lh_live k sigs u /\ list_of_seq r m = list_of_seq b m /\
    lh_copy_guards e sigs m b cap ps h (lh_nested gs us args) /\
    MEM f gs /\ j < LENGTH (lh_ctors f)
    ==> MAP (lh_leval r) us = MAP (lh_leval b) us /\
        MAP (lh_eval k y r d) args = MAP (lh_eval k y b d) args /\
        lh_ctor_meaning k y r d (lh_special_ctor ps us args a) =
        lh_ctor_meaning k u (lh_leval b o lh_actuals us)
          (lh_eval k u b d o lh_feed lh_var args) a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_prepared (lh_record_run [] l) /\ lh_prepared sigs /\
       ~MEM lh_templates sigs /\ lh_block_sources (lh_record_run [] l)`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE; LH_PREPARED; LH_REGISTER; LH_SOURCES_PROGRAM; LH_SOURCES_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_listed (lh_record_run [] l) f /\ lh_k52 sigs m b cap ps us args f`
    STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [REWRITE_RULE[GSYM ALL_MEM; LET_DEF; LET_END_DEF] LH_COPY_GUARDS]) THEN
    ASM_MESON_TAC[LH_LISTED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`u:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;
    `sigs:lh_item list`;`m:num`;`b:num->num`;`cap:num`;`ps:lh_entry list`;`us:lh_level list`;
    `args:lh_term list`;`f:lh_family`;`r:num->num`;`d:num->A`] LH_PACK_FIXED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_binders (lh_fields (EL j (lh_ctors f)))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `f:lh_family` o GEN_REWRITE_RULE I [LH_BLOCK_SOURCES]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
    ASM_MESON_TAC[LH_FIELD_BINDERS; MEM_EL]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC] THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_SPECIAL_MEANING] THEN
  MATCH_MP_TAC LH_KEPT_MEANING THEN EXISTS_TAC `sigs:lh_item list` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`u:lh_symbol->A list->A`;
       `lh_record_run [] l`;`sigs:lh_item list`;`f:lh_family`] LH_EARLIER_CTOR) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
       `sigs:lh_item list`;`m:num`;`b:num->num`;`cap:num`;`ps:lh_entry list`;`h:lh_level`;
       `gs:lh_family list`;`us:lh_level list`;`args:lh_term list`;`f:lh_family`;
       `EL j (lh_ctors f)`] LH_COPY_CTOR_DECL) THEN
    ASM_SIMP_TAC[MEM_EL; LH_DECL; LH_INSTANCE_OK];
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_PACK_FEED; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_K52]]);;
