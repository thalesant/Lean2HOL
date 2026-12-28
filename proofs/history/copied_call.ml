(* At a private copy the global constructor is read through the older
   public key. Only the fixed arguments require a table comparison. *)
let LH_COPIED_CALL_EQUATION = prove
 (`!k:num->A->bool w u y l limit sigs m r cap ps h gs us args f j d.
    let e = lh_record_run [] l in
    let E = lh_eval k u r d and a = EL j (lh_ctors f) in
    lh_program lh_catalog limit [] l /\ lh_indexed e /\ lh_live k e w /\
    lh_ctor_data k w e /\ lh_same_keys e sigs /\ lh_vocab e SUBSET lh_vocab sigs /\
    lh_agrees (lh_vocab e) w u /\ lh_agrees (lh_vocab sigs) u y /\
    lh_live k sigs u /\ lh_fits k u r ps d /\
    lh_copy_guards e sigs m r cap ps h (lh_nested gs us args) /\
    MEM f gs /\ j < LENGTH (lh_ctors f)
    ==> !ix ys. SND (lh_ctor_meaning k u (lh_leval r o lh_actuals us)
                   (E o lh_feed lh_var args) a) ix ys ==>
        let t = lh_run_args k (E (lh_call (lh_name f) us args)) ix in
        lh_run_args k (lh_eval k y r d (lh_call (lh_cname a) us args)) ys =
          lh_make k (lh_leval r h) t j ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_prepared (lh_record_run [] l) /\ lh_prepared sigs /\
       ~MEM lh_templates sigs /\ lh_realization (k:num->A->bool) u sigs m r cap`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_LIVE; LH_PREPARED; LH_REGISTER]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_listed (lh_record_run [] l) f /\ lh_k52 sigs m r cap ps us args f /\
     lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) = lh_leval r h` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [REWRITE_RULE[GSYM ALL_MEM; LET_DEF; LET_END_DEF] LH_COPY_GUARDS]) THEN
    ASM_MESON_TAC[LH_LISTED; LH_SPECIAL; LH_HEIGHT; LH_N3; LH_LEQUIV]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_keeps_ctor (k:num->A->bool) u sigs f j` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`u:lh_symbol->A list->A`;
       `lh_record_run [] l`;`sigs:lh_item list`;`f:lh_family`] LH_EARLIER_CTOR) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_exact_call (k:num->A->bool) u r d f j us args` MP_TAC THENL
   [MATCH_MP_TAC LH_COPY_EXACT THEN MAP_EVERY EXISTS_TAC
     [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`sigs:lh_item list`;
      `m:num`;`cap:num`;`ps:lh_entry list`;`h:lh_level`;`gs:lh_family list`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) y r d
    (lh_call (lh_cname (EL j (lh_ctors f))) us args) =
    lh_eval k u r d (lh_call (lh_cname (EL j (lh_ctors f))) us args)` SUBST1_TAC THENL
   [MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
       `sigs:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`ps:lh_entry list`;`h:lh_level`;
       `gs:lh_family list`;`us:lh_level list`;`args:lh_term list`;`f:lh_family`;
       `EL j (lh_ctors f)`] LH_COPY_CTOR_DECL) THEN
    ASM_SIMP_TAC[MEM_EL; LH_DECL; LH_INSTANCE_OK] THEN STRIP_TAC THEN
    REWRITE_TAC[LH_RUN_CALL] THEN BINOP_TAC THENL
     [AP_THM_TAC THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [LH_AGREES]) THEN
      REWRITE_TAC[LH_VOCAB; IN_ELIM_THM] THEN DISJ1_TAC THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[LH_K52_ARGUMENTS]];
    ASM_REWRITE_TAC[LH_EXACT_CALL; LET_DEF; LET_END_DEF] THEN MESON_TAC[]]);;

let LH_COPIED_CALL = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i j y l limit.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let a = EL i vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\
    i < LENGTH wide /\ LENGTH fs <= i /\
    j < LENGTH (lh_ctors (EL i wide)) /\ j < LENGTH (lh_ctors (lh_owner a))
    ==> !ix ys. SND (lh_ctor_meaning k u r d (EL j (lh_ctors (EL i wide)))) ix ys ==>
        lh_run_args k (lh_eval k y r d
            (lh_call (lh_cname (EL j (lh_ctors (lh_owner a)))) (lh_levels a) (lh_fixed_args a))) ys =
        lh_make k (lh_leval r h) (lh_public_code k u r d vs (i,ix)) j ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  use (ISPECL base LH_ROOT_LIVE) THEN use (ISPECL ren LH_COMPARISON_LIVE) THEN
  use (ISPECL args LH_COMPARISON_INPUTS) THEN
  SUBGOAL_THEN `lh_block_sources e` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_SOURCES_PROGRAM; LH_SOURCES_EMPTY]; ALL_TAC] THEN
  MP_TAC(ISPECL (args @ [`i:num`]) LH_COPY_MEANINGS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[LH_CTOR_MEANINGS] THEN
  DISCH_THEN(MP_TAC o AP_TERM `EL j:((num->A)#(A list->A list->bool))list->(num->A)#(A list->A list->bool)`) THEN
  ASM_SIMP_TAC[EL_MAP] THEN DISCH_THEN(fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  ABBREV_TAC `sigs = APPEND e (lh_permit r (lh_headers m fs))` THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`i:num`] LH_COPY_MATCH) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_CHECK_FAMILIES]; ALL_TAC] THEN
  REWRITE_TAC[LH_ADDRESS; PAIR_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`u:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
    `sigs:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`ps:lh_entry list`;`h:lh_level`;
    `gs:lh_family list`;`us:lh_level list`;`qs:lh_term list`;`f:lh_family`;`j:num`;`d:num->A`]
      (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_COPIED_CALL_EQUATION)) THEN
  ONCE_REWRITE_TAC[GSYM (ASSUME `e = lh_record_run [] l`)] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [EXPAND_TAC "sigs" THEN MATCH_MP_TAC LH_HEADER_PERSISTENCE THEN ASM_MESON_TAC[LH_CHECK_FAMILIES];
      EXPAND_TAC "sigs" THEN REWRITE_TAC[LH_VOCAB_APPEND];
      ASM_MESON_TAC[LH_AGREES];
      ASM_MESON_TAC[LH_LIVE_AGREE];
      EXPAND_TAC "sigs" THEN FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
       [REWRITE_RULE[GSYM ALL_MEM; LET_DEF; LET_END_DEF] LH_EXPANSION]) THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[LH_PUBLIC_CODE; LET_DEF; LET_END_DEF; FST; SND]]);;
