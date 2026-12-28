let LH_READ_CURRENT = prove
 (`!k:num->A->bool raw handler limit l m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d
    ==> lh_row_reading k v r d vs (lh_written_at k u r d wide vs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_READ_ROWS) THEN
  MAP_EVERY EXISTS_TAC [`hits:lh_hit list`;`packs:lh_pack list`;`out:lh_item list`;
    `roots:lh_family list`;`bundles:(lh_family list)list`;`xs:A list`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`] THEN
  ASM_REWRITE_TAC[LH_AGREES]);;

let LH_READ_PAST = prove
 (`!k:num->A->bool raw next limit xs a ys fs ks hits wide vs packs q roots bundles
       w sigs m r cap ps us qs d x.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let b = lh_select_levels old a (MAP (lh_leval r) us) and n = LENGTH us in
    let c = lh_select_cap old a and pars = lh_pars (HD fs) in
    let u = lh_comparison_table k y old n b c fs wide pars (lh_height (HD fs)) vs ks q in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k y old /\
    lh_agrees (lh_vocab (lh_record_run [] l)) (lh_prefix_table k raw handler l) w /\
    lh_same_keys (lh_record_run [] l) sigs /\ ~MEM lh_templates sigs /\
    (!f. MEM f fs ==> lh_k52 sigs m r cap ps us qs f) /\
    FST a = lh_inductives n fs ks hits wide vs packs /\
    list_of_seq b n = MAP (lh_leval r) us /\
    lh_install old n b c fs ks hits wide vs packs (APPEND old (FST (SND a))) /\
    lh_renaming old n fs pars ks hits wide q roots bundles /\
    lh_walk_fields k y b (\t. lh_star k) pars (MAP (lh_eval k w r d) qs) x
    ==> lh_row_reading k w (lh_leval r o lh_actuals us) x vs (lh_written_at k u b x wide vs) /\
        LENGTH qs = LENGTH pars`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_PREFIX) THEN
  let xs = `xs:(lh_tx#lh_item list#(lh_item list)list)list`
  in
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`lh_with_roots (k:num->A->bool) next`;
    `limit:num`;xs] LH_READY_LIVE) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX_READY] o
    check (fun th -> aconv (rand (concl th)) xs)) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[LH_WALK_STACK; LENGTH_MAP]] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_READ_ROWS) THEN
  MAP_EVERY EXISTS_TAC [`hits:lh_hit list`;`packs:lh_pack list`;
    `APPEND (lh_record_run [] xs) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`;
    `roots:lh_family list`;`bundles:(lh_family list)list`;
    `MAP (lh_eval (k:num->A->bool) w r d) qs`;xs;`limit:num`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY REFL_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_ROOT) THEN
    MAP_EVERY EXISTS_TAC [`limit:num`;`ys:(lh_tx#lh_item list#(lh_item list)list)list`;
      `ks:lh_instance list`;`hits:lh_hit list`;`packs:lh_pack list`;`sigs:lh_item list`;
      `m:num`;`cap:num`;`ps:lh_entry list`;`qs:lh_term list`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[LH_ARGUMENT_KEY]]);;

let LH_WRITTEN_PREFIX = prove
 (`!xs a ys.
    lh_includes (APPEND (lh_record_run [] xs) (FST (SND a)))
      (lh_record_run [] (APPEND xs (CONS a ys)))`,
  SUBGOAL_THEN `!l e. lh_includes e (lh_record_run e l)` ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[LH_RECORD_RUN; LH_INCLUDES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_RECORD_OUT; LH_INCLUDES; MEM_APPEND]) THEN
    ASM_MESON_TAC[LH_RECORD_OUT; MEM_APPEND];
    REWRITE_TAC[CONJUNCT1 (SPEC_ALL LH_PROGRAM_APPEND); LH_RECORD_RUN; LH_INCLUDES] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
      [`ys:(lh_tx#lh_item list#(lh_item list)list)list`;`lh_record_out (lh_record_run [] xs) a`]) THEN
    REWRITE_TAC[LH_INCLUDES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[LH_RECORD_OUT; MEM_APPEND]]);;

let LH_CURRENT_COPY_CONTEXT = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out gs us qs.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\ MEM (lh_nested gs us qs) ks
    ==> lh_agrees (lh_vocab e) w v /\ lh_same_keys e sigs /\ ~MEM lh_templates sigs /\
        (!f. MEM f gs ==> lh_k52 sigs m r cap ps us qs f)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] LH_ROOT_LIVE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC LH_HEADER_PERSISTENCE THEN ASM_MESON_TAC[LH_CHECK_FAMILIES];
    ASM_MESON_TAC[LH_LIVE; LH_PREPARED; LH_REGISTER];
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [REWRITE_RULE[GSYM ALL_MEM; LET_DEF; LET_END_DEF] LH_EXPANSION]) THEN
    FIRST_ASSUM(MP_TAC o SPEC `lh_nested gs us qs`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[LH_COPY_GUARDS; LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN MESON_TAC[]]);;
