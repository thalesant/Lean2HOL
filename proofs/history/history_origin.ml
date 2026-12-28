(* Fixed tables, before choosing the earlier row, the field, or a
   sample. The selected later target fixes both label and arity. *)
let LH_ORIGIN_TABLES = new_definition
 `lh_origin_tables (k:num->A->bool) w v x r d s rho e m r0 cap fs hits wide vs q
       now m1 cap1 fs1 hits1 wide1 vs1 q1 names b g N J G K H label <=>
    let ps = lh_pars (HD fs) and ps1 = lh_pars (HD fs1) in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let exp1 = APPEND now (lh_permit r (lh_headers m1 wide1)) in
    let B = lh_catalogue_prefix now wide1 vs1 b in
    let count = LENGTH (lh_indices (EL b wide1)) in
    lh_selected_scope k v exp1 m1 r cap1 wide1 ps1 N K H label b /\
    lh_scan_observers k w v r0 r N J G K H x d s rho B g (label b) count
      e (MAP lh_name fs) (lh_formals m,LENGTH ps) q hits
      now (MAP lh_name fs1) (lh_formals m1,LENGTH ps1) q1 hits1 m (lh_vocab sigs) names /\
    (!i. i < LENGTH ps ==> x i = lh_eval k v r d (s i) /\
        lh_pure (lh_notes k v r N K H d (\j. {}) (s i))) /\
    lh_earlier_observer k w e m r0 cap N J G wide ps x g /\
    (!i. i < LENGTH wide /\ lh_sub s (lh_inst rho (lh_catalogue_call vs i)) = B
         ==> count = LENGTH (lh_indices (EL i wide)))`;;

(* For one occupied later child, either its written prefix comes from
   the feed or the very same earlier witness needs its exact indices. *)
let LH_HISTORY_ORIGIN = prove
 (`!k:num->A->bool w x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       nr names g N J G K H label zs fields y coords rows owner result witness
       a m1 cap1 fs1 ks1 hits1 wide1 vs1 packs1 out1 q1 roots1 bundles1 args z p shape
       n u b es ts sample.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and ps1 = lh_pars (HD fs1) and h1 = lh_height (HD fs1) in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let exp1 = APPEND now (lh_permit r (lh_headers m1 wide1)) in
    let v = lh_comparison_table k a now m1 r cap1 fs1 wide1 ps1 h1 vs1 ks1 q1 in
    let pick = lh_pick_row now exp1 m1 r cap1 wide1 ps1 h1 vs1 in
    let slots = FST (lh_at_row vs1 pick z) and ev = lh_eval k a r in
    let ds = lh_fields (EL (lh_row_tag vs1 z) (lh_ctors (EL (lh_row_index vs1 z) wide1))) in
    let B = lh_catalogue_prefix now wide1 vs1 b in
    let old = lh_truth_rules k (lh_eval k y r0) x coords rows owner result in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\ lh_indexed e /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < LENGTH ps /\
    oc_sizes k /\ lh_live k now a /\ lh_indexed now /\
    lh_install now m1 r cap1 fs1 ks1 hits1 wide1 vs1 packs1 out1 /\
    lh_renaming now m1 fs1 ps1 ks1 hits1 wide1 q1 roots1 bundles1 /\
    lh_walk_fields k a r (\j. lh_star k) ps1 args d /\ z IN lh_row_range vs1 /\
    lh_written_at k v r d wide1 vs1 p z fields /\ lh_match_given k slots shape fields /\
    shape IN lh_choices k ev d slots /\ lh_branch_at k d slots shape n u b es ts /\
    sample IN lh_samples k ev u es /\
    lh_twin_fields e (MAP lh_name fs) (lh_formals m,LENGTH ps) q hits m (lh_vocab sigs) r0
        now (MAP lh_name fs1) (lh_formals m1,LENGTH ps1) q1 hits1 s rho zs ds /\
    (~lh_from_args names s B ==>
       lh_return_row k w e m r0 cap wide ps x zs fields y coords rows owner result witness /\
       lh_origin_tables k w v x r d s rho e m r0 cap fs hits wide vs q
         now m1 cap1 fs1 hits1 wide1 vs1 q1 names b g N J G K H label)
    ==> lh_child_origin names s (\i. lh_inst rho (lh_catalogue_call vs i))
          (lh_prior_inputs old witness) B (MAP (ev (lh_extend_tuple k u sample)) ts)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_CHILD_ORIGIN] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let now = `lh_record_run [] (APPEND xs ys)` in
  let B = `lh_catalogue_prefix (lh_record_run [] (APPEND xs ys)) wide1 vs1 b` in
  ASM_CASES_TAC `lh_from_args names s (lh_catalogue_prefix (lh_record_run [] (APPEND xs ys)) wide1 vs1 b)`
    THENL [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISJ2_TAC] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[LH_ORIGIN_TABLES; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `endd:num->A` STRIP_ASSUME_TAC o
     GEN_REWRITE_RULE I [REWRITE_RULE[LH_WRITTEN_CASE] LH_WRITTEN_AT]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`a:lh_symbol->A list->A`;now;`m1:num`;`r:num->num`;
    `cap1:num`;`fs1:lh_family list`;`ks1:lh_instance list`;`hits1:lh_hit list`;
    `wide1:lh_family list`;`vs1:lh_view list`;`packs1:lh_pack list`;`out1:lh_item list`;
    `q1:lh_instance->num->num`;`roots1:lh_family list`;`bundles1:(lh_family list)list`;
    `args:A list`;`d:num->A`;`z:num`;`N:A->bool`;`K:num->num`;`H:lh_symbol->A lh_note->bool`;
    `label:num->num`] (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SELECTED_SAMPLE)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MP_TAC o SPECL [`shape:A`;`fields:A list`;`endd:num->A`;`n:num`;
      `u:num->A`;`b:num`;`es:lh_term list`;`ts:lh_term list`;`sample:A`])] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `f:lh_term`
     (X_CHOOSE_THEN `inputs:A list` (X_CHOOSE_THEN `cs:A list`
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))] THEN
  let v = `lh_comparison_table (k:num->A->bool) a (lh_record_run [] (APPEND xs ys))
    m1 r cap1 fs1 wide1 (lh_pars (HD fs1)) (lh_height (HD fs1)) vs1 ks1 q1` in
  MP_TAC(INST [v,`v:lh_symbol->A list->A`; `MAP lh_name fs1`,`later:num list`;
      `lh_formals m1,LENGTH (lh_pars (HD fs1))`,`params:lh_level list#num`;
      `q1:lh_instance->num->num`,`ren:lh_instance->num->num`; `fs1:lh_family list`,`gs:lh_family list`;
      `lh_pars (HD fs1)`,`pars:lh_entry list`; `ks1:lh_instance list`,`keys:lh_instance list`;
      `hits1:lh_hit list`,`visits:lh_hit list`;B,`B:lh_term`;`(label:num->num) b`,`tag:num`;
      `LENGTH (lh_indices (EL b wide1))`,`count:num`;
      `MAP (lh_eval (k:num->A->bool) a r (lh_extend_tuple k u sample)) ts`,`is:A list`;
      `lh_fields (EL (lh_row_tag vs1 z) (lh_ctors (EL (lh_row_index vs1 z) wide1)))`,`ds:lh_entry list`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWIN_ORIGIN))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING])) THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `i:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
