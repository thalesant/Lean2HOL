let LH_SOURCE_INDEX_COUNT = prove
 (`!a. lh_source_view a
    ==> LENGTH (lh_indices (lh_spec a)) = LENGTH (lh_indices (lh_owner a))`,
  REWRITE_TAC[LH_SOURCE_VIEW] THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_SPECIAL; LH_INDICES; LH_TOPEN; LH_TSUB_LENGTH; LH_TINST;
                  LH_TMAP; LENGTH_MAP]);;

let LH_INSTALL_INDEX_COUNT = prove
 (`!e m r cap fs ks hits wide vs packs out q roots bundles i.
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\ i < LENGTH wide
    ==> i < LENGTH vs /\
        LENGTH (lh_indices (EL i wide)) = LENGTH (lh_indices (lh_owner (EL i vs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  SUBGOAL_THEN `i < LENGTH (vs:lh_view list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_WIDE_ORDER; LENGTH_MAP]; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `LENGTH (lh_indices (lh_spec (EL i vs)))` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
      `lh_pars (HD fs)`;`lh_height (HD fs)`;`ks:lh_instance list`;`hits:lh_hit list`;
      `wide:lh_family list`;`vs:lh_view list`;`q:lh_instance->num->num`;
      `roots:lh_family list`;`bundles:(lh_family list)list`;`i:num`] LH_ROW_EXPANSION) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[LH_CHECK_FAMILIES]; MESON_TAC[LH_EXPAND_INDICES]];
    MATCH_MP_TAC LH_SOURCE_INDEX_COUNT THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o MATCH_MP LH_SOURCE_VIEWS) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[MEM_EL]]);;

(* A match on public syntax fixes the marker's remaining requests,
   even for an auxiliary of the earlier group. *)
let LH_MATCHED_INDEX_COUNT = prove
 (`!e old us qs r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 q0 roots0 bundles0
       m r cap fs ks hits wide vs packs out q roots bundles i b.
    lh_register e /\ lh_includes out0 e /\
    lh_install old (LENGTH us) r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 /\
    lh_renaming old (LENGTH us) fs0 (lh_pars (HD fs0)) ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    i < LENGTH wide0 /\ LENGTH fs <= b /\
    lh_catalogue_prefix e wide vs b = lh_sub (lh_feed lh_var qs)
      (lh_inst (lh_actuals us) (lh_catalogue_call vs0 i))
    ==> b < LENGTH wide /\ lh_owner (EL b vs) = lh_owner (EL i vs0) /\
        LENGTH (lh_indices (EL b wide)) = LENGTH (lh_indices (EL i wide0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let us = `us:lh_level list` and i = `i:num` and e = `e:lh_item list`
  and vs0 = `vs0:lh_view list` and b = `b:num` in
  let prev = [`old:lh_item list`;`LENGTH (us:lh_level list)`;`r0:num->num`;`cap0:num`;
    `fs0:lh_family list`;`ks0:lh_instance list`;`hits0:lh_hit list`;`wide0:lh_family list`;
    vs0;`packs0:lh_pack list`;`out0:lh_item list`] in
  let pass th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] in
  pass (SPECL (prev @ [`q0:lh_instance->num->num`;`roots0:lh_family list`;
    `bundles0:(lh_family list)list`;i]) LH_INSTALL_INDEX_COUNT) THEN
  pass (SPECL (hd prev::us::tl(tl prev) @ [e;i]) LH_PAIR_LAYOUT) THEN
  MP_TAC(SPECL [e;`wide:lh_family list`;`vs:lh_view list`;b;vs0;i;us;`qs:lh_term list`]
    LH_PAIR_PREFIX) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN DISCH_TAC THEN
    MP_TAC(SPECL [e;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`lh_pars (HD fs)`;
      `lh_height (HD fs)`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
      `vs:lh_view list`;`q:lh_instance->num->num`;`roots:lh_family list`;
      `bundles:(lh_family list)list`;b] LH_PAIR_COPY) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL] o
        check (fun th -> free_in `out:lh_item list` (concl th))) THEN
      ASM_MESON_TAC[LH_CHECK_FAMILIES]; MESON_TAC[]];
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  pass (SPECL [e;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;
    `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;
    `out:lh_item list`;`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;b] LH_INSTALL_INDEX_COUNT) THEN
  ASM_REWRITE_TAC[]);;
