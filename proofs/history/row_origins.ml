(* Only genuine copied coordinates outside the supplied case require
   a choice of observers. Their choice precedes every use of the row. *)
let LH_OBSERVED_COPIES = new_definition
 `lh_observed_copies (k:num->A->bool) v0 v x r d s rho e m r0 cap fs hits wide vs q
       now m1 cap1 fs1 hits1 wide1 vs1 q1 names <=>
    !b. b < LENGTH wide1 /\ ~(b < LENGTH fs1) /\
        ~lh_from_args names s (lh_catalogue_prefix now wide1 vs1 b)
        ==> ?w g N J G K H label.
          lh_agrees (lh_vocab (APPEND e (lh_permit r0 (lh_headers m wide)))) v0 w /\
          lh_origin_tables k w v x r d s rho e m r0 cap fs hits wide vs q
            now m1 cap1 fs1 hits1 wide1 vs1 q1 names b g N J G K H label`;;

let LH_ROW_ORIGINS = prove
 (`!k:num->A->bool v0 x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       nr names zs fields y coords rows owner result witness
       a m1 cap1 fs1 ks1 hits1 wide1 vs1 packs1 out1 q1 roots1 bundles1 args z p shape.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and ps1 = lh_pars (HD fs1) and h1 = lh_height (HD fs1) in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let exp1 = APPEND now (lh_permit r (lh_headers m1 wide1)) in
    let v = lh_comparison_table k a now m1 r cap1 fs1 wide1 ps1 h1 vs1 ks1 q1 in
    let pick = lh_pick_row now exp1 m1 r cap1 wide1 ps1 h1 vs1 in
    let slots = FST (lh_at_row vs1 pick z) and ev = lh_eval k a r in
    let ds = lh_fields (EL (lh_row_tag vs1 z) (lh_ctors (EL (lh_row_index vs1 z) wide1))) in
    let exp = APPEND e (lh_permit r0 (lh_headers m wide)) in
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
    shape IN lh_choices k ev d slots /\
    lh_twin_fields e (MAP lh_name fs) (lh_formals m,LENGTH ps) q hits m (lh_vocab sigs) r0
        now (MAP lh_name fs1) (lh_formals m1,LENGTH ps1) q1 hits1 s rho zs ds /\
    (!w. lh_agrees (lh_vocab exp) v0 w
         ==> lh_return_row k w e m r0 cap wide ps x zs fields y coords rows owner result witness) /\
    lh_observed_copies k v0 v x r d s rho e m r0 cap fs hits wide vs q
        now m1 cap1 fs1 hits1 wide1 vs1 q1 names
    ==> !n u b es ts sample.
        lh_branch_at k d slots shape n u b es ts /\ ~(b < LENGTH fs1) /\
        sample IN lh_samples k ev u es
        ==> lh_child_origin names s (\i. lh_inst rho (lh_catalogue_call vs i))
              (lh_prior_inputs old witness) (lh_catalogue_prefix now wide1 vs1 b)
              (MAP (ev (lh_extend_tuple k u sample)) ts)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_OBSERVED_COPIES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `lh_from_args names s (lh_catalogue_prefix (lh_record_run [] (APPEND xs ys)) wide1 vs1 b)`
    THENL [REWRITE_TAC[LH_CHILD_ORIGIN] THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `b < LENGTH (wide1:lh_family list)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`lh_record_run [] (APPEND xs ys)`;`m1:num`;`r:num->num`;`cap1:num`;
      `fs1:lh_family list`;`ks1:lh_instance list`;`hits1:lh_hit list`;`wide1:lh_family list`;
      `vs1:lh_view list`;`packs1:lh_pack list`;`out1:lh_item list`;`z:num`] LH_INSTALLED_TARGET) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MATCH_MP_TAC o SPECL [`k:num->A->bool`;`d:num->A`;`shape:A`;
       `n:num`;`u:num->A`;`b:num`;`es:lh_term list`;`ts:lh_term list`]) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> let t = SPEC `b:num` th in
    if is_exists (snd(dest_imp(concl t))) then MP_TAC t else failwith "target") THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_ORIGIN)) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  DISCH_TAC THEN CONJ_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

let LH_PERSISTENT_RETURN = prove
 (`!k:num->A->bool e m r cap fs ks hits wide vs packs out u x fields y
       xs witness l p.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let z = lh_row_number k witness in
    let c = EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let cs = lh_row_range vs and owner = lh_row_index vs and ev = lh_eval k y r in
    let prev = lh_truth_rules k ev x cs rows owner result in
    let C = lh_written_at k u r x wide vs in
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_prepared e /\ lh_agrees (lh_vocab e) y u /\
    lh_prepared exp /\
    lh_walk_fields k y r (\j. lh_star k) ps xs x /\
    lh_applicable prev witness /\ z IN cs /\ C p z fields /\
    lh_match_given k (rows z) (SND (lh_unpair k witness)) fields /\
    lh_field_tuple k (rows z) fields = SND (lh_unpair k witness) /\
    0 < l /\ (!j. j IN cs ==> lh_layout k ev l x (rows j)) /\
    lh_predicate_presentation k ev x cs rows owner result (lh_generated prev) C
    ==> !w. lh_agrees (lh_vocab exp) u w
         ==> lh_return_row k w e m r cap wide ps x (lh_fields c) fields y cs rows owner result witness`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALLED_RETURN)) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[LH_AGREES] THEN GEN_TAC THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `z:lh_symbol` o GEN_REWRITE_RULE I [LH_AGREES])) THEN
  ASM_MESON_TAC[LH_VOCAB_APPEND; SUBSET]);;
