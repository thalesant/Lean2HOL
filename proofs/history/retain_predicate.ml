let LH_RETAIN_PREDICATE = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let sys = lh_truth_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result in
    let D = lh_index_domain k w r d wide and copy = \i. ~(i < LENGTH fs) in
    let pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | D z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_leval r h = 0 /\
    (!z j ys. D z /\ copy (FST z) /\ j IN lh_row_range vs /\
              lh_written_at k u r d wide vs z j ys ==> lh_star k IN lh_el k (pub z)) /\
    lh_copy_data k sys copy X P
    ==> (!j. j IN lh_row_range vs ==> lh_layout k ev (SUC cap) d (rows j)) /\
        lh_predicate_presentation k ev d (lh_row_range vs) rows (lh_row_index vs)
           result (lh_generated sys) (lh_written_at k u r d wide vs) /\
        (!z. z IN lh_generated sys <=>
             ?j ys. j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys) /\
        (!z. D z ==> pub z = lh_prp k (z IN lh_generated sys))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL params LH_RESTORE_PREDICATE) THEN
  MP_TAC(ISPECL params LH_INSTALLED_PRESENTATION) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN STRIP_TAC THEN
  let present = FIRST_ASSUM(fun th -> if is_eq(concl th)
    then SUBST1_TAC th THEN FIRST_ASSUM ACCEPT_TAC else failwith "generated") in
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [present; ALL_TAC] THEN CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PRESENTED_CASES) THEN
    EXISTS_TAC `SUC cap` THEN REWRITE_TAC[LT_0; ETA_AX] THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE present);
    GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[LH_TRUTH_GENERATED; GSYM LH_PRED_HEADER] THEN
    FIRST_X_ASSUM(fun th -> let law = SPEC `z:num#A list` th in
      if is_imp(concl law) && is_eq(snd(dest_imp(concl law)))
      then MP_TAC law else failwith "public code") THEN
    ASM_REWRITE_TAC[LH_DESCRIPTOR_CODE; LET_DEF; LET_END_DEF] THEN MESON_TAC[]]);;
