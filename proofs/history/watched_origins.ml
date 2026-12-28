let LH_WATCHED_BLOCK = new_definition
 `lh_watched_block (k:num->A->bool) raw next l m r cap fs ks hits wide vs q d <=>
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    !xs a ys gs us qs ks0 hits0 wide0 vs0 packs0 q0 roots0 bundles0 x f.
      let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
      let r0 = lh_select_levels old a (MAP (lh_leval r) us) and n = LENGTH us in
      let c = lh_select_cap old a and pars = lh_pars (HD gs) in
      let u0 = lh_comparison_table k y old n r0 c gs wide0 pars (lh_height (HD gs)) vs0 ks0 q0 in
      l = APPEND xs (CONS a ys) /\ MEM (lh_nested gs us qs) ks /\ MEM f gs /\
      FST a = lh_inductives n gs ks0 hits0 wide0 vs0 packs0 /\
      list_of_seq r0 n = MAP (lh_leval r) us /\
      lh_install old n r0 c gs ks0 hits0 wide0 vs0 packs0 (APPEND old (FST (SND a))) /\
      lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
      lh_walk_fields k y r0 (\t. lh_star k) pars (MAP (lh_eval k v r d) qs) x /\
      (!i. i < LENGTH qs ==> lh_eval k v r d (lh_feed lh_var qs i) = x i) /\
      lh_leval r0 (lh_height (HD gs)) = 0
      ==> !i. i < LENGTH wide /\ ~(i < LENGTH fs) /\
             ~lh_from_args (lh_call_mask l fs (lh_name f)) (lh_feed lh_var qs) (lh_catalogue_prefix e wide vs i)
             ==> lh_comparison_watches k u0 u x r d old n r0 c gs wide0 e m cap fs wide
                   (lh_catalogue_prefix e wide vs i) i`;;

let LH_WATCHED_ORIGINS = prove
 (`!k:num->A->bool raw next limit l m r cap fs ks hits wide vs packs out q roots bundles zs d.
    let e = lh_record_run [] l and w = lh_prefix_table k raw (lh_with_roots k next) l in
    let ps = lh_pars (HD fs) in
    lh_prefix_ready k raw (lh_with_roots k next) limit l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\
    lh_watched_block k raw next l m r cap fs ks hits wide vs q d
    ==> lh_observed_block k raw next l m r cap fs ks hits wide vs q d`,
  REWRITE_TAC[LH_OBSERVED_BLOCK; LH_OBSERVED_COPIES; LH_WATCHED_BLOCK; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `a:lh_tx#lh_item list#(lh_item list)list`;`ys:(lh_tx#lh_item list#(lh_item list)list)list`;
    `gs:lh_family list`;`us:lh_level list`;`qs:lh_term list`;`ks0:lh_instance list`;
    `hits0:lh_hit list`;`wide0:lh_family list`;`vs0:lh_view list`;`packs0:lh_pack list`;
    `q0:lh_instance->num->num`;`roots0:lh_family list`;`bundles0:(lh_family list)list`;
    `x:num->A`;`f:lh_family`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MP_TAC o SPEC `i:num`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var(lhs(concl th)))) THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OBSERVED_TARGET)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;
