let LH_PREDICATE_UNNESTED = prove
 (`!k:num->A->bool w e m r cap fs hits wide vs packs out xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs [] hits wide vs packs out /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_leval r h = 0
    ==> ?q roots bundles.
        lh_renaming e m fs ps [] hits wide q roots bundles /\
        let u = lh_comparison_table k w e m r cap fs wide ps h vs [] q in
        let exp = APPEND e (lh_permit r (lh_headers m wide)) in
        let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
        let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
        let sys = lh_truth_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result in
        let D = lh_index_domain k w r d wide in
        let pub = lh_public_code k u r d vs in
        (!j. j IN lh_row_range vs ==> lh_layout k ev (SUC cap) d (rows j)) /\
        lh_predicate_presentation k ev d (lh_row_range vs) rows (lh_row_index vs)
           result (lh_generated sys) (lh_written_at k u r d wide vs) /\
        (!z. z IN lh_generated sys <=>
             ?j ys. j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys) /\
        (!z. D z ==> pub z = lh_prp k (z IN lh_generated sys))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_RENAMING_EXISTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_NO_COPIES) THEN
  MAP_EVERY EXISTS_TAC [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`[]:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] LH_RETAIN_PREDICATE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[LH_INDEX_DOMAIN] THEN MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LH_EMPTY_PUBLIC THEN
  ASM_REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; LH_INDEX_DOMAIN] THEN MESON_TAC[]);;
