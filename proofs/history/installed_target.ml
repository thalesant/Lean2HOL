(* Exclude padding before requesting an observer. The slot already
   carries a target checked in the field trace. *)
let LH_TRACE_TARGET = prove
 (`!zs e m r cap p q fs ps h g c u own js ss slots rs.
    lh_field_trace e m r cap p q fs ps h g c u own js zs ss slots rs
    ==> !k:num->A->bool d shape n z i ds ts.
         lh_branch_at k d slots shape n z i ds ts ==> i < LENGTH fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FIELD_TRACE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_BRANCH_AT; LH_SLOT_CASE] THEN
  FIRST_X_ASSUM(fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
  ASM_MESON_TAC[LH_INPUT_TARGET]);;

let LH_INSTALLED_TARGET = prove
 (`!e m r cap fs ks hits wide vs packs out z.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    lh_install e m r cap fs ks hits wide vs packs out /\ z IN lh_row_range vs
    ==> !k:num->A->bool d shape n u i ds ts.
         lh_branch_at k d (FST (lh_at_row vs pick z)) shape n u i ds ts
         ==> i < LENGTH wide`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  MP_TAC(SPECL [`e:lh_item list`;`APPEND e (lh_permit r (lh_headers m wide))`;`m:num`;
    `r:num->num`;`cap:num`;`wide:lh_family list`;`lh_pars (HD fs)`;`lh_height (HD fs)`;
    `vs:lh_view list`;`z:num`] LH_CHOSEN_TRACE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_WIDE_ORDER]; ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN(ACCEPT_TAC o MATCH_MP LH_TRACE_TARGET));;

let LH_ROW_TWINS = prove
 (`!l0 limit0 l limit e0 us r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 q0 roots0 bundles0
     e m r cap fs ks hits wide vs packs out q roots bundles qs i z b z' j.
    let ps = lh_pars (HD fs) and ps0 = lh_pars (HD fs0) in
    let p = (lh_formals m,LENGTH ps) and p0 = (lh_formals (LENGTH us),LENGTH ps0) in
    let s = MAP lh_name fs and s0 = MAP lh_name fs0 in
    let a = lh_row_ctor vs z' and a0 = lh_row_ctor vs0 z in
    let c = EL (lh_row_tag vs z') (lh_ctors (EL (lh_row_index vs z') wide)) in
    let c0 = EL (lh_row_tag vs0 z) (lh_ctors (EL (lh_row_index vs0 z) wide0)) in
    let sigs0 = APPEND e0 (lh_permit r0 (lh_headers (LENGTH us) fs0)) in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_program lh_catalog limit0 [] l0 /\ e0 = lh_record_run [] l0 /\ lh_prepared sigs0 /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\ lh_prepared sigs /\
    lh_install e0 (LENGTH us) r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 /\
    lh_renaming e0 (LENGTH us) fs0 ps0 ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_row_at vs0 i z j /\ lh_row_at vs b z' j /\ a = lh_special_ctor ps us qs a0
    ==> lh_twin_fields e0 s0 p0 q0 hits0 (LENGTH us) (lh_vocab sigs0) r0
          e s p q hits (lh_feed lh_var qs) (lh_actuals us)
          (lh_fields c0) (lh_fields c)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_TWINS)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_ROW_AT]) THEN
  ASM_REWRITE_TAC[LH_ROW_INDEX; LH_ROW_TAG]);;
