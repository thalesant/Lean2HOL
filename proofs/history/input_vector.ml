let LH_INPUT_VECTOR = prove
 (`!ds k:num->A->bool w r d b zs p.
    oc_sizes k /\ lh_input_types k (lh_eval k w r) d ds b /\
    lh_walk_fields k w r d (MAP lh_assume ds) zs p
    ==> ALL (lh_valid k) zs /\
        lh_tuple k zs IN lh_samples k (lh_eval k w r) d ds /\
        lh_extend_tuple k d (lh_tuple k zs) = p /\
        (!x. lh_read_inputs k ds x (lh_tuple k zs) = lh_run_args k x zs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; LH_WALK_FIELDS; LH_INPUT_TYPES; LH_ENTRY_INJ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[LH_EXTEND_TUPLE; LH_UNTUPLE_TUPLE; ALL; REVERSE; ITLIST;
      LH_SAMPLES; IN_SING; LH_READ_INPUTS; LH_RUN_ARGS]; ALL_TAC] THEN
  SUBST_ALL_TAC(GSYM (ASSUME `h = (a:lh_term)`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `lh_push (x:A) d`;`(b:A->A) o lh_pair k x`;`xs:A list`;`p:num->A`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) x` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_ELEMENT_VALID; LH_TYPED]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_unpair (k:num->A->bool) (lh_pair k x (lh_tuple k xs)) = (x,lh_tuple k xs)`
    ASSUME_TAC THENL [MATCH_MP_TAC LH_INPUT_VALID THEN MAP_EVERY EXISTS_TAC
     [`lh_eval (k:num->A->bool) w r`;`d:num->A`;`h:lh_term`;`t:lh_term list`;
      `b:A->A`;`i:num`;`j:num`] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ALL; LH_EXTEND_TUPLE_CONS] THEN
  ASM_REWRITE_TAC[LH_SAMPLES; LH_IN_SIGMA; LH_TUPLE; LH_READ_INPUTS; LH_RUN_ARGS] THEN
  MAP_EVERY EXISTS_TAC [`x:A`;`lh_tuple (k:num->A->bool) xs`] THEN ASM_REWRITE_TAC[]);;

let LH_SECTION_SAMPLE = prove
 (`!k:num->A->bool w r u ds y rho p es ts js b zs z.
    oc_sizes k /\ lh_input_types k (lh_eval k w r) u ds b /\
    lh_parallel k w r u (MAP lh_assume ds) y rho p es
      (\v. MAP (lh_eval k w r v) ts) (\v. MAP (lh_eval k y rho v) js) /\
    lh_walk_fields k y rho p es zs z
    ==> lh_tuple k zs IN lh_samples k (lh_eval k w r) u ds /\
        MAP (lh_eval k w r (lh_extend_tuple k u (lh_tuple k zs))) ts =
          MAP (lh_eval k y rho z) js /\
        (!x. lh_read_inputs k ds x (lh_tuple k zs) = lh_run_args k x zs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`zs:A list`;`MAP (lh_eval (k:num->A->bool) y rho z) js`] o
    MATCH_MP LH_PARALLEL_WALK) THEN
  REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [EXISTS_TAC `z:num->A` THEN ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`ds:lh_term list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `r:num->num`;`u:num->A`;`b:A->A`;`zs:A list`;`e:num->A`] LH_INPUT_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;
