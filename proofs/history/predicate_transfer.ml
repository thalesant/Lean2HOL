let LH_PREDICATE_TRANSFER = prove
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
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_block_sources e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_leval r h = 0 /\
    (!z. D z /\ LENGTH fs <= FST z ==>
         lh_local_predicate k (SND z) (lh_owner_meanings k u r d (EL (FST z) vs)) (pub z)) /\
    lh_copy_data k sys copy X P
    ==> (!j. j IN lh_row_range vs ==> lh_layout k ev (SUC cap) d (rows j)) /\
        lh_predicate_presentation k ev d (lh_row_range vs) rows (lh_row_index vs)
           result (lh_generated sys) (lh_written_at k u r d wide vs) /\
        (!z. z IN lh_generated sys <=>
             ?j ys. j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys) /\
        (!z. D z ==> pub z = lh_prp k (z IN lh_generated sys)) /\
        (!i js y. i < LENGTH fs /\ lh_index_domain k w r d fs (i,js) /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
        ==> lh_local_predicate k js (lh_ctor_meanings k y r d (EL i fs))
             (lh_run_args k (y (lh_global (lh_name (EL i fs)) (list_of_seq r m)) []) (APPEND xs js)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  let apply th facts = MP (REWRITE_RULE[LET_DEF; LET_END_DEF] (ISPECL params th))
                            (end_itlist CONJ facts) in
  DISCH_THEN(fun pre ->
    let facts = CONJUNCTS pre in
    let common = [el 0 facts; el 1 facts; el 2 facts; el 4 facts;
                  el 5 facts; el 6 facts; el 7 facts] in
    let intro = apply LH_PREDICATE_INTROS (butlast facts) in
    let retained = apply LH_RETAIN_PREDICATE (common @ [intro; last facts]) in
    let rows,rest = CONJ_PAIR retained in
    let pres,rest = CONJ_PAIR rest in
    let cases,truth = CONJ_PAIR rest in
    let exports = apply LH_PREDICATE_EXPORT (common @ [cases; truth]) in
    ACCEPT_TAC(CONJ rows (CONJ pres (CONJ cases (CONJ truth exports))))));;
