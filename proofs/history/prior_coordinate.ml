(* The earlier original's catalogue expression still contains its
   formals. Instantiate levels first and substitute the actual feed. *)
let LH_ORIGINAL_SPECIALIZATION = prove
 (`!e us r cap fs ks hits wide vs packs out i qs.
    lh_install e (LENGTH us) r cap fs ks hits wide vs packs out /\
    i < LENGTH fs /\ LENGTH qs = LENGTH (lh_pars (HD fs))
    ==> lh_call (lh_name (EL i fs)) us qs =
         lh_sub (lh_feed lh_var qs) (lh_inst (lh_actuals us) (lh_catalogue_call vs i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP LH_ROOT_VIEW o CONJ th)) THEN
  REWRITE_TAC[LH_ORIGINAL_VIEW] THEN STRIP_TAC THEN
  SUBST_ALL_TAC(SYM(ASSUME `LENGTH (qs:lh_term list) = LENGTH (lh_pars (HD fs))`)) THEN
  ASM_REWRITE_TAC[LH_CATALOGUE_CALL; LH_OWNER; LH_LEVELS; LH_FIXED_ARGS; LH_INST;
    LH_CALL; LH_APPS_MAP; LH_MAP_LEVELS; LH_APPS_SUB; LH_SUB; GSYM MAP_o] THEN
  MP_TAC(SPECL [`us:lh_level list`;`qs:lh_term list`] LH_PAIR_ORIGINAL) THEN
  REWRITE_TAC[LH_OPEN_MANY; LH_INST] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* Read a true restored application using just the root installation.
   This implication needs no equality of the later copied predicates. *)
let LH_ORIGINAL_TRUTH = prove
 (`!k:num->A->bool y e m r cap fs ks hits wide vs packs out x d w i js.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k y e m r cap fs wide ps h vs in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let sys = lh_truth_rules k (lh_eval k y r) d (lh_row_range vs) rows (lh_row_index vs) result in
    oc_sizes k /\ lh_live k e y /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_walk_fields k y r (\j. lh_star k) ps x d /\ lh_leval r h = 0 /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v w /\
    i < LENGTH fs /\ lh_index_domain k y r d fs (i,js) /\
    lh_star k IN lh_el k (lh_run_args k (w (lh_global (lh_name (EL i fs)) (list_of_seq r m)) [])
       (APPEND x js))
    ==> (i,js) IN lh_generated sys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`y:lh_symbol->A list->A`,`w:lh_symbol->A list->A`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ROOT_LIVE))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MP_TAC o SPECL [`i:num`;`x:A list`;`d:num->A`;`js:A list`] o CONJUNCT2 o CONJUNCT2)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `lh_global (lh_name (EL i fs)) (list_of_seq r m)` o
    GEN_REWRITE_RULE I [LH_AGREES]) THEN
  ASM_SIMP_TAC[LH_ROOT_KEY; LH_EXPANDED_CODE; LET_DEF; LET_END_DEF; LH_PRED_HEADER;
               GSYM LH_TRUTH_GENERATED] THEN
  DISCH_TAC THEN DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE (RAND_CONV o RAND_CONV) [th])) THEN
  FIRST_ASSUM(fun sz -> let law = CONJUNCT1(CONJUNCT2(MATCH_MP LH_PRP_LAWS sz)) in
    REWRITE_TAC[law]) THEN MESON_TAC[]);;

let LH_PRIOR_COORDINATE = prove
 (`!k:num->A->bool y e m r cap fs ks hits wide vs packs out x d w b a us qs f.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k y e m r cap fs wide ps h vs in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let sys = lh_truth_rules k (lh_eval k y r) d (lh_row_range vs) rows (lh_row_index vs) result in
    oc_sizes k /\ lh_live k e y /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_walk_fields k y r (\j. lh_star k) ps x d /\ lh_leval r h = 0 /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v w /\
    MEM f fs /\ m = LENGTH us /\ list_of_seq r m = MAP (lh_leval b) us /\
    x = MAP (lh_eval k w b a) qs
    ==> ?i. i < LENGTH fs /\ EL i fs = f /\
        lh_call (lh_name f) us qs = lh_sub (lh_feed lh_var qs)
          (lh_inst (lh_actuals us) (lh_catalogue_call vs i)) /\
        (!js. lh_index_spine k (lh_eval k y r) d (lh_indices f) js /\
              lh_star k IN lh_el k
                (lh_run_args k (lh_eval k w b a (lh_call (lh_name f) us qs)) js)
              ==> (i,js) IN lh_generated sys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MEM_EXISTS_EL]) THEN
  EXISTS_TAC `i:num` THEN REWRITE_TAC[ASSUME `f:lh_family = EL i fs`; ASSUME `i < LENGTH (fs:lh_family list)`] THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL LH_ORIGINAL_SPECIALIZATION) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP LH_WALK_STACK) THEN
    REWRITE_TAC[ASSUME `x = MAP (lh_eval (k:num->A->bool) w b a) qs`; LENGTH_MAP] THEN
    DISCH_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `m = LENGTH (us:lh_level list)`]) THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ORIGINAL_TRUTH)) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_RUN_CALL]) THEN
    REWRITE_TAC[ASSUME `list_of_seq r m = MAP (lh_leval b) us`; ASSUME `x = MAP (lh_eval (k:num->A->bool) w b a) qs`; LH_RUN_APPEND; LH_INDEX_DOMAIN; FST; SND] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
