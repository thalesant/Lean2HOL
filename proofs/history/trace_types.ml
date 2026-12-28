(* A motive can live below some input domains. Obtain one classifier
   from each checked binder before varying its preceding values. *)
let LH_UNIFORM_DOMAIN = prove
 (`!k:num->A->bool w e m r cap p h g c u a b.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_compact_domain p (lh_derives e m r cap) r cap h g c u a b
    ==> ?i. !d. lh_fits k w r c d ==> lh_eval k w r d b IN lh_class k i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_COMPACT_DOMAIN; LH_HAS] THEN
  STRIP_TAC THEN EXISTS_TAC `lh_leval r u'` THEN
  SUBGOAL_THEN `lh_holds (k:num->A->bool) w r c b b (lh_sort_tm u')` MP_TAC THENL
   [ASM_MESON_TAC[LH_RELATIVE]; ASM_SIMP_TAC[LH_HOLDS; LH_SAT; LH_EVAL; LH_EL_POINTS]]);;

let LH_TRACE_INPUT_TYPES = prove
 (`!bs k:num->A->bool w e exp m r cap p fs ps h g c u a i js ds ts j.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_input_trace exp m r cap p (lh_derives e m r cap) fs ps h g c u a bs i js ds ts
    ==> ?n. !d b. lh_fits k w r c d /\
             (!t. t IN lh_samples k (lh_eval k w r) d ds ==> b t IN lh_class k j)
             ==> lh_input_types k (lh_eval k w r) d ds b /\
                 lh_input_product k (lh_eval k w r) d ds b IN lh_class k n`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LH_INPUT_TRACE] THEN STRIP_TAC THENL
   [EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[LH_SAMPLES; IN_SING; LH_INPUT_TYPES;
      LH_INPUT_PRODUCT] THEN MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`p:lh_goal->bool`;
    `fs:lh_family list`;`ps:lh_entry list`;`h':lh_level`;`lh_ext g b`;`lh_ext c d`;
    `lh_rup u`;`c':lh_term`;`i:num`;`js:lh_term list`;`rest:lh_term list`;`ts:lh_term list`;`j:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `n:num` (LABEL_TAC "tail"))] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`p:lh_goal->bool`;`h':lh_level`;`g:lh_entry list`;
    `c:lh_entry list`;`u:num->num`;`b:lh_term`;`d:lh_term`] LH_UNIFORM_DOMAIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `l:num`)] THEN
  EXISTS_TAC `lh_imax l n` THEN ASM_REWRITE_TAC[LH_INPUT_TYPES; LH_INPUT_PRODUCT;
    LH_SAMPLES; LH_IN_SIGMA] THEN
  MAP_EVERY X_GEN_TAC [`z:num->A`;`B:A->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN lh_el k (lh_eval k w r z d) ==>
    lh_input_types k (lh_eval k w r) (lh_push x z) rest (B o lh_pair k x) /\
    lh_input_product k (lh_eval k w r) (lh_push x z) rest (B o lh_pair k x) IN lh_class k n`
    ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REMOVE_THEN "tail" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[o_THM; LH_FITS_EXT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_typed (k:num->A->bool) l n (lh_eval k w r z d)
    (\x. lh_input_product k (lh_eval k w r) (lh_push x z) rest (B o lh_pair k x))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LH_TYPED]; ASM_MESON_TAC[LH_PI_FORM]]);;
