let LH_PACK_REALIZE = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho l limit.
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
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    lh_root_operations k w v y m r fs ps h
    ==> !j. j IN lh_row_range vs ==>
        let i = lh_row_index vs j and a = EL (lh_row_index vs j) vs in
        let op = lh_eval k y rho d
            (lh_call (lh_cname (lh_row_ctor vs j)) (lh_levels a) (lh_fixed_args a)) in
        i < LENGTH vs /\ lh_row_tag vs j < LENGTH (lh_ctors (lh_owner a)) /\
        !ix ys. SND (lh_ctor_meaning k y rho d (lh_row_ctor vs j)) ix ys ==>
          lh_public_code k y rho d vs (i,ix) IN lh_class k (lh_leval r h) /\
          ?s f. lh_applicable sys (s,f) /\ lh_row_number k s = j /\
                lh_out sys (s,f) = ((i,ix),lh_run_args k op ys) /\
                lh_stored k ev d rows s f F = ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  let y = `y:lh_symbol->A list->A` and rho = `rho:num->num` in
  let run = args @ [y;`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`] in
  use (ISPECL args LH_RESTORED_APPLICABLE) THEN DISCH_THEN(LABEL_TAC "recover") THEN
  use (ISPECL run LH_CONSTRUCTOR_OUTPUT) THEN DISCH_THEN(LABEL_TAC "output") THEN
  use (ISPECL (args @ [y;rho]) LH_PACK_FIBRES) THEN DISCH_THEN(LABEL_TAC "fibres") THEN
  use (ISPECL (run @ [rho]) LH_PACK_FIELDS) THEN DISCH_THEN(LABEL_TAC "fields") THEN
  use (ISPECL (run @ [rho]) LH_PACK_ROW_DATA) THEN DISCH_THEN(LABEL_TAC "info") THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REMOVE_THEN "info" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REMOVE_THEN "fibres" (MP_TAC o SPEC `lh_row_index vs j`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "class"))))] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]] THEN
  MAP_EVERY X_GEN_TAC [`ix:A list`;`ys:A list`] THEN DISCH_TAC THEN
  let z = `lh_row_index vs j,ix:A list` in
  REMOVE_THEN "fields" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MP_TAC o SPECL [z;`ys:A list`] o CONJUNCT2)] THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN(fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP (snd(EQ_IMP_RULE th)))) THEN
  REMOVE_THEN "recover" (MP_TAC o SPECL [z;`j:num`;`ys:A list`]) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(fun p -> FIRST_ASSUM(fun a ->
    MP_TAC(MATCH_MP (fst(EQ_IMP_RULE th)) (CONJ p a))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `f:A->A` (fun th ->
    STRIP_ASSUME_TAC th THEN
    REMOVE_THEN "output" (MP_TAC o REWRITE_RULE (tl(CONJUNCTS th)) o
      C MATCH_MP (CONJUNCT1 th) o SPECL [`s:A`;`f:A->A`])))) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "class" (MP_TAC o SPEC `ix:A list`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th ->
      SUBST1_TAC(CONJUNCT1 th) THEN ACCEPT_TAC(CONJUNCT2 th))];
    MAP_EVERY EXISTS_TAC [`s:A`;`f:A->A`] THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[LH_RUN_CALL]]);;
