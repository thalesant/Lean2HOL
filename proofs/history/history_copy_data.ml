let LH_EARLIER_PREDICATES = new_definition
 `lh_earlier_predicates (k:num->A->bool) raw handler l <=>
    !xs a ys. l = APPEND xs (CONS a ys) ==>
      let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
      lh_ctor_data k y old /\ lh_predicate_complete k y old`;;

let LH_HISTORY_PRIOR_BLOCKS = prove
 (`!k:num->A->bool raw next limit l m r cap fs ks hits wide vs packs out q roots bundles zs d.
    let handler = lh_with_roots k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) and ev = lh_eval k w r in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let cs = lh_row_range vs in
    let sys = lh_truth_rules k ev d cs rows (lh_row_index vs) result in
    let copy = \i. ~(i < LENGTH fs) and pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | lh_index_domain k w r d wide z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\
    lh_earlier_predicates k raw handler l /\
    lh_observed_block k raw next l m r cap fs ks hits wide vs q d /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ lh_leval r h = 0
    ==> lh_prior_blocks sys copy (lh_catalogue_domain k w r d wide) X P
           (lh_catalogue_prefix e wide vs) (lh_call_rank l fs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_ALL_PRIOR] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`c:num`;`ts:lh_level list`;`args:lh_term list`;`j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `j < LENGTH (wide:lh_family list)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    REWRITE_TAC[LH_CATALOGUE_DOMAIN; IN_ELIM_THM; LH_INDEX_DOMAIN; FST] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  MP_TAC(SPECL [`lh_record_run [] l`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `lh_pars (HD fs)`;`lh_height (HD fs)`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`q:lh_instance->num->num`;
    `roots:lh_family list`;`bundles:(lh_family list)list`;`j:num`] LH_COPY_MATCH) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
    [ASM_MESON_TAC[LH_CHECK_FAMILIES]; ASM_MESON_TAC[NOT_LT]]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_FRONT; PAIR_EQ] o MATCH_MP LH_EXPAND_FRONT) THEN
  UNDISCH_TAC `lh_call c ts args = lh_catalogue_prefix (lh_record_run [] l) wide vs j` THEN
  UNDISCH_TAC `lh_address (EL j vs) = (us,qs,f)` THEN
  REWRITE_TAC[LH_ADDRESS; PAIR_EQ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_CATALOGUE_PREFIX; LH_CATALOGUE_CALL; LH_CALL_INJECTIVE] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`lh_with_roots (k:num->A->bool) next`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`m:num`;`r:num->num`;`cap:num`;
    `fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;`gs:lh_family list`;
    `us:lh_level list`;`qs:lh_term list`;`zs:A list`;`d:num->A`] LH_INSTALLED_OWNER) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM LH_PREFIX_TABLE] THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `xs:(lh_tx#lh_item list#(lh_item list)list)list`
      (X_CHOOSE_THEN `a:lh_tx#lh_item list#(lh_item list)list`
        (X_CHOOSE_THEN `ys:(lh_tx#lh_item list#(lh_item list)list)list` STRIP_ASSUME_TAC)))] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF]
    (SPEC_ALL(GEN_REWRITE_RULE I [LH_EARLIER_PREDICATES] th))))) THEN
  STRIP_TAC THEN SUBST_ALL_TAC(ASSUME `l = APPEND xs (CONS (a:lh_tx#lh_item list#(lh_item list)list) ys)`) THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PRIOR_OWNER)) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_REWRITE_TAC[LH_ADDRESS]);;

let LH_HISTORY_COPY_DATA = prove
 (`!k:num->A->bool raw next limit l m r cap fs ks hits wide vs packs out q roots bundles zs d.
    let handler = lh_with_roots k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) and ev = lh_eval k w r in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let cs = lh_row_range vs in
    let sys = lh_truth_rules k ev d cs rows (lh_row_index vs) result in
    let copy = \i. ~(i < LENGTH fs) and pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | lh_index_domain k w r d wide z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\
    lh_earlier_predicates k raw handler l /\
    lh_observed_block k raw next l m r cap fs ks hits wide vs q d /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ lh_leval r h = 0
    ==> lh_copy_data k sys copy X P`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_PRIOR_BLOCKS)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    `limit:num`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;`m:num`;`r:num->num`;`cap:num`;
    `fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;`q:lh_instance->num->num`;
    `roots:lh_family list`;`bundles:(lh_family list)list`;`zs:A list`;`d:num->A`]
    LH_HISTORY_CATALOGUE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  REWRITE_TAC[LH_COPY_DATA] THEN
  MAP_EVERY EXISTS_TAC [`lh_catalogue_domain (k:num->A->bool)
    (lh_prefix_table k raw (lh_with_roots k next) l) r d wide`;
    `lh_eval (k:num->A->bool) (lh_comparison_table k
      (lh_prefix_table k raw (lh_with_roots k next) l) (lh_record_run [] l) m r cap
       fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs ks q) r d`;
    `lh_catalogue_prefix (lh_record_run [] l) wide vs`;`lh_call_rank l fs`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[IN_ELIM_THM; LH_CATALOGUE_DOMAIN; PAIR] THEN MESON_TAC[]);;
