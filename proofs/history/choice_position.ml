let LH_CHOICE_AT = prove
 (`!xs ys a catalog cap e k:num->A->bool handler pick base w z.
    let raw = lh_choose_raw k handler pick base e w (APPEND xs (CONS a ys)) in
    lh_program catalog cap e (APPEND xs (CONS a ys)) /\ lh_post_key a z
    ==> raw z = pick (lh_record_run e xs) (lh_build k raw handler e w xs) a z`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND;LH_BUILD;LH_RECORD_RUN] THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_CHOOSE_RAW]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_POST_DISJOINT) THEN
  SUBGOAL_THEN `~lh_post_key h z` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `a:lh_tx#lh_item list#(lh_item list)list` THEN
    ASM_REWRITE_TAC[MEM_APPEND; MEM]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_CHOICE_TAIL) THEN
  DISCH_THEN(MP_TAC o SPECL [`k:num->A->bool`;
     `handler:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`;
     `pick:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A`;
     `base:lh_symbol->A`;
     `w:lh_symbol->A list->A`]) THEN
  REWRITE_TAC[LH_RAW_AGREEMENT; MEM_APPEND] THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_raw_agreement t
    (lh_choose_raw (k:num->A->bool) handler pick base e w (CONS h (APPEND t (CONS a ys))))
    (lh_choose_raw k handler pick base (lh_record_out e h)
      (lh_advance k (pick e w h) handler e w h) (APPEND t (CONS a ys)))` MP_TAC THENL
   [REWRITE_TAC[LH_RAW_AGREEMENT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_RAW_PREFIX) THEN
  DISCH_THEN(MP_TAC o SPECL [`k:num->A->bool`;
     `handler:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`;
    `lh_record_out e (h:lh_tx#lh_item list#(lh_item list)list)`;
    `lh_advance (k:num->A->bool) (pick e w h) handler e w h`]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[REWRITE_RULE[LET_DEF;LET_END_DEF] LH_CHOICE_HEAD] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [LH_CHOOSE_RAW] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PROGRAM]) THEN
  ASM_MESON_TAC[]);;

let LH_AX_BY_PREFIX = prove
 (`!l k:num->A->bool raw handler e w.
    (!xs a ys. l = APPEND xs (CONS a ys) /\ lh_ax k raw handler e w xs
       ==> lh_raw_test k (lh_build k raw handler e w xs) raw (lh_contribution a) (FST a))
    ==> lh_ax k raw handler e w l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_AX] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_raw_test (k:num->A->bool) w raw (lh_contribution h) (FST h)`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`[]:(lh_tx#lh_item list#(lh_item list)list)list`;
      `h:lh_tx#lh_item list#(lh_item list)list`;
      `t:(lh_tx#lh_item list#(lh_item list)list)list`]) THEN
    REWRITE_TAC[APPEND;LH_AX;LH_BUILD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
     [`CONS h (xs:(lh_tx#lh_item list#(lh_item list)list)list)`;
      `a:lh_tx#lh_item list#(lh_item list)list`;
      `ys:(lh_tx#lh_item list#(lh_item list)list)list`]) THEN
  ASM_REWRITE_TAC[APPEND; LH_BUILD; LH_AX]);;

let LH_PICK_POSTULATE = new_definition
 `lh_pick_postulate sel provide (base:lh_symbol->A) (e:lh_item list)
     (w:lh_symbol->A list->A) (a:lh_tx#lh_item list#(lh_item list)list) z =
    if sel e a z then provide e w a z else base z`;;

let LH_CHOSEN_RAW = new_definition
 `lh_chosen_raw (k:num->A->bool) handler sel provide base l =
    lh_choose_raw k handler (lh_pick_postulate sel provide base) base [] (lh_initial k) l`;;

let LH_CHOSEN_AT = prove
 (`!k:num->A->bool handler sel provide base catalog cap l xs a ys z.
    let raw = lh_chosen_raw k handler sel provide base l in
    let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
    lh_program catalog cap [] l /\ l = APPEND xs (CONS a ys) /\ lh_post_key a z
    ==> raw z = if sel e a z then provide e w a z else base z`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_CHOSEN_RAW; LH_PREFIX_TABLE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM LH_PICK_POSTULATE] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_CHOICE_AT) THEN
  ASM_MESON_TAC[]);;

let LH_TEST_SUBSET = new_definition
 `lh_test_subset (k:num->A->bool) where_key values w (e:E) a <=>
    !c n t ns. FST a = lh_ordinary c n t lh_postulate /\
      MEM (lh_checked c ns) (lh_contribution a) /\ where_key e a (lh_global c ns)
      ==> values (lh_global c ns) IN lh_el k (lh_eval k w (lh_from_list ns) (\i. lh_star k) t)`;;
