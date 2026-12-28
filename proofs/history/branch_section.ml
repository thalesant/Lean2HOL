let LH_CHILD_CODE = new_definition
 `lh_child_code (k:num->A->bool) w r u ds ts motive x t =
    lh_app k (lh_run_args k motive (MAP (lh_eval k w r (lh_extend_tuple k u t)) ts))
      (lh_read_inputs k ds x t)`;;

let LH_CHILD_PRODUCT = prove
 (`!k:num->A->bool w r u ds ts y rho d ls xs x tail s.
    let p = lh_row_values d xs in
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    let n = LENGTH xs + LENGTH (CONS x tail) in
    let b = lh_child_code k w r u ds ts (EL (lh_target s) ls) x in
    oc_sizes k /\ lh_target s < LENGTH ls /\
    lh_input_types k (lh_eval k w r) u ds b /\
    lh_parallel k w r u (MAP lh_assume ds) y rho p (lh_inputs s)
      (\z. MAP (lh_eval k w r z) ts) (\z. MAP (lh_eval k y rho z) (lh_child_args s))
    ==> lh_eval k y rho q (lh_ih (LENGTH ls) n (LENGTH xs) s) =
        lh_input_product k (lh_eval k w r) u ds b`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `p = lh_row_values (d:num->A) xs` THEN
  ABBREV_TAC `b = lh_child_code (k:num->A->bool) w r u ds ts (EL (lh_target s) ls) x` THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] (INST_TYPE [`:A list`,`:B`] LH_IH_PRODUCT)) THEN
  MAP_EVERY EXISTS_TAC [`\z. MAP (lh_eval (k:num->A->bool) w r z) ts`;
    `\z. MAP (lh_eval (k:num->A->bool) y rho z) (lh_child_args s)`] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `u:num->A`;`ds:lh_term list`;`y:lh_symbol->A list->A`;`rho:num->num`;`p:num->A`;
    `lh_inputs s`;`ts:lh_term list`;`lh_child_args s`;`b:A->A`;`zs:A list`;
    `lh_row_values (p:num->A) zs`] LH_SECTION_SAMPLE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  EXPAND_TAC "b" THEN ASM_REWRITE_TAC[LH_CHILD_CODE]);;

let LH_CHILD_SECTION = prove
 (`!k:num->A->bool w r u ds ts y rho d ls xs x tail s a.
    let p = lh_row_values d xs in
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    let n = LENGTH xs + LENGTH (CONS x tail) in
    let b = lh_child_code k w r u ds ts (EL (lh_target s) ls) x in
    oc_sizes k /\ lh_target s < LENGTH ls /\
    lh_input_types k (lh_eval k w r) u ds b /\
    (!t. t IN lh_samples k (lh_eval k w r) u ds ==> a t IN lh_el k (b t)) /\
    lh_parallel k w r u (MAP lh_assume ds) y rho p (lh_inputs s)
      (\z. MAP (lh_eval k w r z) ts) (\z. MAP (lh_eval k y rho z) (lh_child_args s))
    ==> let section = lh_curry_inputs k (lh_eval k w r) u ds a in
        section IN lh_el k (lh_eval k y rho q (lh_ih (LENGTH ls) n (LENGTH xs) s)) /\
        (!t. t IN lh_samples k (lh_eval k w r) u ds ==> lh_read_inputs k ds section t = a t)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `u:num->A`;`ds:lh_term list`;`ts:lh_term list`;`y:lh_symbol->A list->A`;
    `rho:num->num`;`d:num->A`;`ls:A list`;`xs:A list`;`x:A`;`tail:A list`;`s:lh_shape`]
    LH_CHILD_PRODUCT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC LH_INPUT_BETA THEN ASM_REWRITE_TAC[]);;

let LH_BRANCH_SECTION = prove
 (`!k:num->A->bool w y e m r cap fs rho ps h g c u f ds ts d ls xs x tail s j a.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let p = lh_row_values d xs in
    let q = lh_row_values d (APPEND (APPEND ls xs) (CONS x tail)) in
    let n = LENGTH xs + LENGTH (CONS x tail) in
    let b = lh_child_code k w r (p o u) ds ts (EL (lh_target s) ls) x in
    let samples = lh_samples k (lh_eval k w r) (p o u) ds in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_fits k w r g p /\ lh_fits k w r c (p o u) /\
    lh_input_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
       fs ps h g c u f (lh_inputs s) (lh_target s) (lh_child_args s) ds ts /\
    lh_target s < LENGTH ls /\
    (!t. t IN samples ==> b t IN lh_class k j) /\
    (!t. t IN samples ==> a t IN lh_el k (b t))
    ==> let section = lh_curry_inputs k (lh_eval k w r) (p o u) ds a in
        section IN lh_el k (lh_eval k y rho q (lh_ih (LENGTH ls) n (LENGTH xs) s)) /\
        (!t. t IN samples ==> lh_read_inputs k ds section t = a t)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CHILD_SECTION) THEN
  EXISTS_TAC `ts:lh_term list` THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MP_TAC(ISPECL [`lh_inputs s`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
      `e:lh_item list`;`APPEND e (lh_permit r (lh_headers m fs))`;`m:num`;
      `r:num->num`;`cap:num`;`lh_derives (APPEND e (lh_permit r (lh_headers m fs))) m r cap`;
      `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`g:lh_entry list`;`c:lh_entry list`;
      `u:num->num`;`f:lh_term`;`lh_target s`;`lh_child_args s`;`ds:lh_term list`;
      `ts:lh_term list`;`j:num`] LH_TRACE_INPUT_TYPES) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CHOOSE_THEN (MP_TAC o SPECL [`lh_row_values (d:num->A) xs o (u:num->num)`;
      `lh_child_code (k:num->A->bool) w r (lh_row_values d xs o (u:num->num)) ds ts (EL (lh_target s) ls) x`])) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; MESON_TAC[]];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_BRANCH_PARALLEL) THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`fs:lh_family list`;
      `lh_derives e m r cap`;`ps:lh_entry list`;`h:lh_level`;`g:lh_entry list`;
      `c:lh_entry list`;`f:lh_term`;`lh_target s`] THEN ASM_REWRITE_TAC[]]);;
