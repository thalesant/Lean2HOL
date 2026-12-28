let LH_IH_PRODUCT = prove
 (`!k:num->A->bool w r u ds y rho d ls xs x tail s f:(num->A)->B g b.
    let p = lh_row_values d xs in
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    let n = LENGTH xs + LENGTH (CONS x tail) in
    lh_target s < LENGTH ls /\
    lh_parallel k w r u (MAP lh_assume ds) y rho p (lh_inputs s) f g /\
    (!zs. lh_walk_fields k y rho p (lh_inputs s) zs (lh_row_values p zs) ==>
       b (lh_tuple k zs) = lh_app k
         (lh_run_args k (EL (lh_target s) ls)
           (MAP (lh_eval k y rho (lh_row_values p zs)) (lh_child_args s)))
         (lh_run_args k x zs))
    ==> lh_eval k y rho q (lh_ih (LENGTH ls) n (LENGTH xs) s) =
        lh_input_product k (lh_eval k w r) u ds b`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_IH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (INST_TYPE [`:bool`,`:B`] LH_SECTION_PRODUCT) THEN
  MAP_EVERY EXISTS_TAC [`\z:num->A. T`;`\z:num->A. T`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_SECTION_SHIFT THEN
    MAP_EVERY EXISTS_TAC [`lh_row_values (d:num->A) xs`;`f:(num->A)->B`;`g:(num->A)->B`] THEN
    ASM_REWRITE_TAC[LH_INSERT_VALUES]; ALL_TAC] THEN
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST_ALL_TAC o CONJUNCT2 o MATCH_MP LH_WALK_STACK) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [LH_WALK_TREN]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_INSERT_VALUES]) THEN
  ASM_SIMP_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_IH_TARGET]);;

let LH_IH_SECTION = prove
 (`!k:num->A->bool w r u ds y rho d ls xs x tail s f:(num->A)->B g b a.
    let p = lh_row_values d xs in
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    let n = LENGTH xs + LENGTH (CONS x tail) in
    oc_sizes k /\ lh_input_types k (lh_eval k w r) u ds b /\
    (!t. t IN lh_samples k (lh_eval k w r) u ds ==> a t IN lh_el k (b t)) /\
    lh_target s < LENGTH ls /\
    lh_parallel k w r u (MAP lh_assume ds) y rho p (lh_inputs s) f g /\
    (!zs. lh_walk_fields k y rho p (lh_inputs s) zs (lh_row_values p zs) ==>
       b (lh_tuple k zs) = lh_app k
         (lh_run_args k (EL (lh_target s) ls)
           (MAP (lh_eval k y rho (lh_row_values p zs)) (lh_child_args s)))
         (lh_run_args k x zs))
    ==> let z = lh_curry_inputs k (lh_eval k w r) u ds a in
        z IN lh_el k (lh_eval k y rho q (lh_ih (LENGTH ls) n (LENGTH xs) s)) /\
        (!t. t IN lh_samples k (lh_eval k w r) u ds ==> lh_read_inputs k ds z t = a t)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`u:num->A`;
    `ds:lh_term list`;`y:lh_symbol->A list->A`;`rho:num->num`;`d:num->A`;
    `ls:A list`;`xs:A list`;`x:A`;`tail:A list`;`s:lh_shape`;
    `f:(num->A)->B`;`g:(num->A)->B`;`b:A->A`] LH_IH_PRODUCT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC LH_INPUT_BETA THEN ASM_REWRITE_TAC[]);;

let LH_RECUR_SECTION = prove
 (`!k:num->A->bool w r u ds y rho d ps ls xs x tail s f:(num->A)->B g a us vs peers.
    let base = lh_row_values d ps in
    let p = lh_row_values base xs in
    let q = lh_row_values base (APPEND (APPEND ls xs) (CONS x tail)) in
    let n = LENGTH xs + LENGTH (CONS x tail) in
    lh_pcount vs = LENGTH ps /\ lh_width vs = LENGTH ls /\
    lh_parallel k w r u (MAP lh_assume ds) y rho p (lh_inputs s) f g /\
    (!zs. lh_walk_fields k y rho p (lh_inputs s) zs (lh_row_values p zs) ==>
       a (lh_tuple k zs) = lh_app k
         (lh_run_args k (lh_run_args k
          (y (lh_global (EL (lh_target s) peers) (MAP (lh_leval rho) us)) [])
          (APPEND ps ls))
          (MAP (lh_eval k y rho (lh_row_values p zs)) (lh_child_args s)))
         (lh_run_args k x zs))
    ==> lh_eval k y rho q (lh_recur_call us vs peers n (LENGTH xs) s) =
        lh_curry_inputs k (lh_eval k w r) u ds a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_RECUR_CALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (INST_TYPE [`:bool`,`:B`] LH_SECTION_LAMBDA) THEN
  MAP_EVERY EXISTS_TAC [`\z:num->A. T`;`\z:num->A. T`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_SECTION_SHIFT THEN
    MAP_EVERY EXISTS_TAC [`lh_row_values (lh_row_values (d:num->A) ps) xs`;`f:(num->A)->B`;`g:(num->A)->B`] THEN
    ASM_REWRITE_TAC[LH_INSERT_VALUES]; ALL_TAC] THEN
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST_ALL_TAC o CONJUNCT2 o MATCH_MP LH_WALK_STACK) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [LH_WALK_TREN]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_INSERT_VALUES]) THEN
  ASM_SIMP_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ANSWER_TARGET]);;
