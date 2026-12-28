(* A written witness and an applicable compact rule determine one
   another at a fixed row, output coordinate and vector of fields. *)
let LH_WRITTEN_APPLICABLE = prove
 (`!k:num->A->bool v d cs rows owner result node code written h.
    let sys = lh_compact_rules k v d cs rows owner result node in
    oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
    lh_connected k v d cs rows owner result node code /\
    (!j. j IN cs ==>
      (!q ys. written q j ys ==>
          lh_field_tuple k (rows j) ys IN lh_choices k v d (rows j) /\
          lh_match_given k (rows j) (lh_field_tuple k (rows j) ys) ys /\
          q = lh_index_at v (lh_extend_tuple k d (lh_field_tuple k (rows j) ys))
                (owner j) (result j)) /\
      (!x ys. x IN lh_choices k v d (rows j) ==>
          (lh_actual_fields k v d (rows j) 0 x (code o lh_port_target k v d (rows j) 0 x) ys <=>
           lh_match_given k (rows j) x ys /\
           written (lh_index_at v (lh_extend_tuple k d x) (owner j) (result j)) j ys)))
    ==> !q j ys. j IN cs /\ written q j ys <=>
        ?s f. lh_applicable sys (s,f) /\ lh_row_number k s = j /\
              lh_shape_index k v d owner result s = q /\ lh_stored k v d rows s f F = ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN FIRST_ASSUM(MP_TAC o check (is_conj o rand o concl) o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_THEN(CONJUNCTS_THEN2
      (MP_TAC o SPECL [`q:num#A list`;`ys:A list`]) ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `x = lh_field_tuple (k:num->A->bool) (rows (j:num)) ys` THEN
    SUBGOAL_THEN `lh_valid (k:num->A->bool) x` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_CHOICES_SMALL; LH_SMALL_IN; LH_STAGE_VALID]; ALL_TAC] THEN
    EXISTS_TAC `lh_pair (k:num->A->bool) (lh_nat k j) x` THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;
       `cs:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;
       `node:A->(A->A)->A`;`code:num#A list->A`;`lh_pair (k:num->A->bool) (lh_nat k j) x`;
       `ys:A list`] LH_COMPACT_CONSTRUCT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LH_SHAPE_TARGET; LH_NUMBERED_PAIR] THEN
      CONJ_TAC THENL [REWRITE_TAC[LH_SHAPE_SET; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN EXISTS_TAC `f:A->A` THEN
      ASM_SIMP_TAC[LH_NUMBERED_PAIR; LH_SHAPE_INDEX; LET_DEF; LET_END_DEF]];
    DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_COMPACT_APPLICABLE]) THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`h:num`;`d:num->A`;
      `cs:num->bool`;`rows:num->lh_slot list`;`s:A`] LH_SHAPE_LAYOUT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;
       `cs:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;
       `node:A->(A->A)->A`;`code:num#A list->A`;`s:A`;`f:A->A`] LH_COMPACT_FIELDS) THEN
    ASM_REWRITE_TAC[LH_SHAPE_TARGET] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_SHAPE_INDEX; LET_DEF; LET_END_DEF]) THEN
    ASM_MESON_TAC[]]);;

let LH_RESTORED_APPLICABLE = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z)
    ==> !z j ys. j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys <=>
        ?s f. lh_applicable sys (s,f) /\ lh_row_number k s = j /\
              lh_shape_index k ev d (lh_row_index vs) result s = z /\
              lh_stored k ev d rows s f F = ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL params LH_RESTORED_CONNECTED) THEN
  MP_TAC(ISPECL params LH_RESTORED_REPACK) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  ABBREV_TAC `c = lh_descriptor_code (k:num->A->bool) w v e m r cap wide ps h vs d` THEN
  SUBGOAL_THEN `lh_prepared e /\ lh_realization (k:num->A->bool) w e m r cap /\
    lh_fits k w r ps d /\ MAP lh_outline wide = MAP (lh_outline o lh_spec) vs`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE; LH_WIDE_ORDER; LH_PARAMS_AGREE; LH_AGREES_REFL; LH_BLOCK_CONTEXT]; ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WRITTEN_APPLICABLE) THEN
  MAP_EVERY EXISTS_TAC [`c:num#A list->A`;`lh_layout_height r cap h`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_LAYOUT_HEIGHT] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_COMPILED_LAYOUT THEN ASM_REWRITE_TAC[]]);;

let LH_RESTORED_OUTPUT = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z)
    ==> !s f. lh_applicable sys (s,f) ==>
          let z = lh_shape_index k ev d (lh_row_index vs) result s in
          let j = lh_row_number k s and ys = lh_stored k ev d rows s f F in
          let a = lh_make k (lh_leval r h) (public z) (lh_row_tag vs j) ys in
          D z /\ j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys /\
          lh_out sys (s,f) = (z,a) /\ a IN lh_el k (public z)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL params LH_RESTORED_APPLICABLE) THEN
  MP_TAC(ISPECL params LH_RESTORED_CONNECTED) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "boundary" o last o CONJUNCTS)] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "rows")] THEN
  MAP_EVERY X_GEN_TAC [`s:A`;`f:A->A`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_COMPACT_APPLICABLE]) THEN
  REMOVE_THEN "boundary" (MP_TAC o SPEC `s:A`) THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC (TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "rows" (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY EXISTS_TAC [`s:A`;`f:A->A`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[LH_COMPACT_RULES; LH_SHAPE_RULES; LH_OUT; FST; SND];
      GEN_REWRITE_TAC I [LH_COMPACT_CASES] THEN
      MAP_EVERY EXISTS_TAC [`s:A`;`f:A->A`] THEN ASM_REWRITE_TAC[]]]);;
