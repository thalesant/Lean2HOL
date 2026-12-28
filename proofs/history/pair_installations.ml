(* Use the same public interpretation for both rows. The two comparison
   tables keep their own private names and level assignments. *)
let LH_ROW_READING = new_definition
 `lh_row_reading (k:num->A->bool) y rho d vs (C:num#A list->num->A list->bool) <=>
   !z. z IN lh_row_range vs ==>
     (!p ys. C p z ys <=> FST p = lh_row_index vs z /\
        SND (lh_ctor_meaning k y rho d (lh_row_ctor vs z)) (SND p) ys)`;;

let LH_READ_ROWS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y l limit rho.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\ list_of_seq rho m = list_of_seq r m
    ==> lh_row_reading k y rho d vs (lh_written_at k u r d wide vs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_ROW_READING] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PACK_FIELDS)) THEN
  MESON_TAC[]);;

let LH_PAIR_LAYOUT = prove
 (`!old (us:lh_level list) r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 e i.
    let a = EL i vs0 and ps = lh_pars (HD fs0) in
    lh_install old (LENGTH us) r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 /\
    lh_includes out0 e /\ i < LENGTH vs0
    ==> lh_listed e (lh_owner a) /\
        (lh_original_view (LENGTH us) ps (lh_owner a) a \/
         lh_spec a = lh_special ps (lh_levels a) (lh_fixed_args a) (lh_owner a)) /\
        LENGTH (lh_fixed_args a) = LENGTH (lh_pars (lh_owner a)) /\
        ALL (lh_scope (LENGTH ps)) (lh_fixed_args a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  MP_TAC(SPECL [`old:lh_item list`;`LENGTH (us:lh_level list)`;`r0:num->num`;`cap0:num`;
    `fs0:lh_family list`;`lh_pars (HD fs0)`;`lh_height (HD fs0)`;`ks0:lh_instance list`;
    `hits0:lh_hit list`;`wide0:lh_family list`;`vs0:lh_view list`;`EL i (vs0:lh_view list)`;
    `e:lh_item list`] LH_SUPPLY_LAYOUT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MEM_EL] THEN FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_INCLUDES]) THEN
    ASM_REWRITE_TAC[MEM_APPEND; MEM; LH_INCLUDES] THEN MESON_TAC[];
    MESON_TAC[]]);;

let LH_PAIR_INSTALLATIONS = prove
 (`!k:num->A->bool y r d u e old us qs r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0
       m cap fs ks hits wide vs packs out q roots bundles C0 C.
    let ps = lh_pars (HD fs) and pars = lh_pars (HD fs0) in
    lh_block_sources e /\ lh_register e /\
    lh_install old (LENGTH us) r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 /\
    lh_includes out0 e /\ LENGTH qs = LENGTH pars /\
    (!n. n < LENGTH qs ==> lh_eval k y r d (lh_feed lh_var qs n) = u n) /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_row_reading k y (lh_leval r o lh_actuals us) u vs0 C0 /\
    lh_row_reading k y r d vs C
    ==> !p z ys b.
        z IN lh_row_range vs0 /\ C0 p z ys /\ ~(b < LENGTH fs) /\
        lh_catalogue_prefix e wide vs b = lh_sub (lh_feed lh_var qs)
          (lh_inst (lh_actuals us) (lh_catalogue_call vs0 (FST p)))
        ==> b < LENGTH wide /\ lh_row_at vs0 (FST p) z (lh_row_tag vs0 z) /\
            ?z'. z' IN lh_row_range vs /\ lh_row_at vs b z' (lh_row_tag vs0 z) /\
               lh_row_ctor vs z' = lh_special_ctor ps us qs (lh_row_ctor vs0 z) /\
               C (b,SND p) z' ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; NOT_LT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST (p:num#A list) < LENGTH (vs0:lh_view list)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_ROW_BOUNDS o MATCH_MP LH_ROW_RANGE_AT) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_ROW_READING] o
     check (fun th -> free_in `C0:num#A list->num->A list->bool` (concl th))) THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  let us = `us:lh_level list` and ps = `lh_pars (HD fs)` and e = `e:lh_item list`
  and vs0 = `vs0:lh_view list` and i = `FST (p:num#A list)` in
  MP_TAC(SPECL [`old:lh_item list`;us;`r0:num->num`;`cap0:num`;`fs0:lh_family list`;
    `ks0:lh_instance list`;`hits0:lh_hit list`;`wide0:lh_family list`;vs0;`packs0:lh_pack list`;
    `out0:lh_item list`;e;i] LH_PAIR_LAYOUT) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;`u:num->A`;
    e;vs0;`z:num`;`lh_pars (HD fs0)`;us;`qs:lh_term list`;ps;`wide:lh_family list`;
    `vs:lh_view list`;`b:num`;`C0:num#A list->num->A list->bool`;
    `C:num#A list->num->A list->bool`;`p:num#A list`;`ys:A list`] LH_PAIR_WRITTEN) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [DISCH_TAC THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PAIR_COPY) THEN
    MAP_EVERY EXISTS_TAC [`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`lh_height (HD fs)`;
      `ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
      `q:lh_instance->num->num`;`roots:lh_family list`;
      `bundles:(lh_family list)list`] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL] o
      check (fun th -> free_in `out:lh_item list` (concl th))) THEN
    ASM_MESON_TAC[LH_CHECK_FAMILIES];
    ASM_MESON_TAC[LH_ROW_READING];
    ASM_MESON_TAC[LH_ROW_READING]]);;
