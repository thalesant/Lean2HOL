let LH_GENERATED_MOTIVES = prove
 (`!k:num->A->bool ev d vs rows result node D j ls.
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    (!z x. D z /\ x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k j) /\
    (!s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
       D (lh_shape_index k ev d (lh_row_index vs) result s))
    ==> !w. w IN lh_generated sys ==>
        D (FST w) /\ lh_motive_code k ls (FST w) (SND w) IN lh_class k j`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `(D:num#A list->bool) (FST (w:(num#A list)#A))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_GENERATED_CASES]) THEN
    REWRITE_TAC[EXISTS_PAIR_THM; LH_COMPACT_APPLICABLE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[LH_COMPACT_RULES; LH_SHAPE_RULES; LH_OUT] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LH_FIBER; IN_ELIM_THM]]);;

let LH_PACK_SOLUTION = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho l limit level ls.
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
    let j = lh_leval rho level in
    let goal = \w. lh_el k (lh_motive_code k ls (FST w) (SND w)) in
    let act = lh_run_method k ev d rows (\z. EL (LENGTH vs + z) ls) in
    lh_elim (APPEND e (lh_permit rho (lh_headers m wide))) m rho cap wide h level /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m
    /\ (!z. D z ==> lh_el k (public z) = lh_fiber sys z /\
              !x. x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k j) /\
    (!s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
       D (lh_shape_index k ev d (lh_row_index vs) result s) /\
       (!b. b IN lh_shape_ports k ev d rows s ==> D (lh_shape_target k ev d rows s b))) /\
    (!z. z < LENGTH (lh_rows vs) ==>
       ?p. LENGTH p = LENGTH vs + z /\
           (!i. i < LENGTH vs + z ==> EL i p = EL i ls) /\
           EL (LENGTH vs + z) ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_method vs z)))
    ==> lh_methods sys goal act /\ lh_compatible sys goal act /\
        lh_solves sys goal act (lh_answer sys goal act)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  use (ISPECL (args @ [`y:lh_symbol->A list->A`;`rho:num->num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`lh_leval rho level`;`ls:A list`])
      LH_PACK_METHODS) THEN DISCH_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC (TAUT `((q ==> r) /\ q) ==> q /\ r`) THEN CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC LH_ANSWER_SOLVES THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_ELIM]) THENL
   [ALL_TAC;
    use (ISPECL (args @ [`rho:num->num`]) LH_PACK_DISTINGUISHES) THEN DISCH_TAC THEN
    use (ISPECL args LH_RESTORED_CONNECTED) THEN DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
    MATCH_MP_TAC LH_METHOD_COMPATIBLE THEN
    EXISTS_TAC `lh_descriptor_code (k:num->A->bool) w
      (lh_root_table k w e m r cap fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs)
      e m r cap wide (lh_pars (HD fs)) (lh_height (HD fs)) vs d` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  ABBREV_TAC `exp = APPEND e (lh_permit r (lh_headers m wide))` THEN
  ABBREV_TAC `pick = lh_pick_row e exp m r cap wide ps h vs` THEN
  ABBREV_TAC `rows = FST o lh_at_row vs pick` THEN
  ABBREV_TAC `result = SND o lh_at_row vs pick` THEN
  ABBREV_TAC `c = lh_descriptor_code (k:num->A->bool) w v e m r cap wide ps h vs d` THEN
  ABBREV_TAC `node = lh_compiled_node (k:num->A->bool) w e m r cap wide ps h vs d` THEN
  ABBREV_TAC `ev = lh_eval (k:num->A->bool) w r` THEN
  ABBREV_TAC `D = lh_index_domain (k:num->A->bool) w r d wide` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`ev:(num->A)->lh_term->A`;`d:num->A`;`vs:lh_view list`;
    `rows:num->lh_slot list`;`result:num->lh_term list`;`node:A->(A->A)->A`;`D:num#A list->bool`;
    `lh_leval rho level`;`ls:A list`] LH_GENERATED_MOTIVES) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC (ISPECL [`k:num->A->bool`;
    `lh_compact_rules (k:num->A->bool) ev d (lh_row_range vs) rows (lh_row_index vs) result node`;
    `\w:(num#A list)#A. lh_motive_code (k:num->A->bool) ls (FST w) (SND w)`]
      LH_PROOF_COMPATIBLE |> REWRITE_RULE[]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_LEQUIV; LH_LEVAL]);;
