let LH_TEST_SPLIT = prove
 (`!k:num->A->bool raw sel provide base w (e:lh_item list) a.
    (!z. lh_post_key a z ==> raw z = if sel e a z then provide e w a z else base z)
    ==> (lh_raw_test k w raw (lh_contribution a) (FST a) <=>
         lh_test_subset k sel (provide e w a) w e a /\
         lh_test_subset k (\e a z. ~sel e a z) base w e a)`,
  REWRITE_TAC[LH_TEST_SUBSET; LH_RAW_TEST; LH_POST_KEY] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC; STRIP_TAC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lh_global c ns`) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC; ASM_MESON_TAC[]; ALL_TAC; ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN TRY COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let LH_CHOSEN_TEST = prove
 (`!k:num->A->bool handler sel provide base catalog cap l xs a ys.
    let raw = lh_chosen_raw k handler sel provide base l in
    let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
    lh_program catalog cap [] l /\ l = APPEND xs (CONS a ys)
    ==> (lh_raw_test k w raw (lh_contribution a) (FST a) <=>
         lh_test_subset k sel (provide e w a) w e a /\
         lh_test_subset k (\e a z. ~sel e a z) base w e a)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_TEST_SPLIT THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_CHOSEN_AT) THEN ASM_MESON_TAC[]);;

let LH_SELECTIVE_AX = prove
 (`!k:num->A->bool handler sel provide base catalog cap l.
    let raw = lh_chosen_raw k handler sel provide base l in
    lh_program catalog cap [] l /\
    (!xs a ys. let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
        l = APPEND xs (CONS a ys) /\ lh_ax k raw handler [] (lh_initial k) xs
        ==> lh_test_subset k sel (provide e w a) w e a)
    ==> (lh_ax k raw handler [] (lh_initial k) l <=>
         !xs a ys. let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
           l = APPEND xs (CONS a ys) ==> lh_test_subset k (\e a z. ~sel e a z) base w e a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`;
    `handler:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`;
    `sel:lh_item list->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->bool`;
    `provide:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A`;
    `base:lh_symbol->A`;`catalog:lh_item list->lh_role->num->lh_term->bool`;`cap:num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`] (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_CHOSEN_TEST)) THEN
  ASM_REWRITE_TAC[LH_PREFIX_TABLE] THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `lh_ax (k:num->A->bool) (lh_chosen_raw k handler sel provide base l)
        handler [] (lh_initial k) l` THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) then
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] else failwith "split") THEN
    REWRITE_TAC[LH_FOLD_APPEND;LH_AX] THEN ASM_MESON_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC LH_AX_BY_PREFIX THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_PREFIX_TABLE]) THEN ASM_MESON_TAC[]]);;
