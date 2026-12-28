let LH_MIXED_PREFIX = prove
 (`!k:num->A->bool raw handler catalog cap xs ys.
    oc_sizes k /\ lh_program catalog cap [] (APPEND xs ys) /\
    lh_ax k raw handler [] (lh_initial k) (APPEND xs ys) /\ lh_remaining k raw handler [] (lh_initial k) (APPEND xs ys)
    ==> let e = lh_record_run [] xs and w = lh_build k raw handler [] (lh_initial k) xs in
        lh_live k e w /\ lh_agrees (lh_vocab e) w
                    (lh_build k raw handler [] (lh_initial k) (APPEND xs ys))`,
  REWRITE_TAC[LH_PROGRAM_APPEND; LH_FOLD_APPEND; LH_REMAINING_APPEND; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`catalog:lh_item list->lh_role->num->lh_term->bool`;
    `cap:num`;`[]:lh_item list`;`lh_initial (k:num->A->bool)`] LH_MIXED_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LH_LIVE_EMPTY; LH_INDEXED; MEM]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`ys:(lh_tx#lh_item list#(lh_item list)list)list`;
    `k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`catalog:lh_item list->lh_role->num->lh_term->bool`;`cap:num`;
    `lh_record_run [] xs`;`lh_build (k:num->A->bool) raw handler [] (lh_initial k) xs`] LH_MIXED_RUN) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let LH_MIXED_SOUND = prove
 (`!k:num->A->bool raw handler catalog cap l.
    oc_sizes k /\ lh_program catalog cap [] l /\
    lh_ax k raw handler [] (lh_initial k) l /\ lh_remaining k raw handler [] (lh_initial k) l
    ==> let e = lh_record_run [] l and w = lh_build k raw handler [] (lh_initial k) l in
        !m r b g x y t. lh_derives e m r b (lh_eq g x y t) ==> lh_holds k w r g x y t`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_live (k:num->A->bool) (lh_record_run [] l) (lh_build k raw handler [] (lh_initial k) l)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
      `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`catalog:lh_item list->lh_role->num->lh_term->bool`;`cap:num`;
      `l:(lh_tx#lh_item list#(lh_item list)list)list`;`[]:(lh_tx#lh_item list#(lh_item list)list)list`]
      LH_MIXED_PREFIX) THEN ASM_REWRITE_TAC[APPEND_NIL; LET_DEF; LET_END_DEF] THEN MESON_TAC[];
    ASM_MESON_TAC[LH_LIVE; LH_RELATIVE]]);;

let LH_PLAIN_CLOSED = prove
 (`!l k:num->A->bool raw handler e w.
    ALL lh_plain_record l ==> lh_remaining k raw handler e w l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; LH_REMAINING] THEN ASM_MESON_TAC[]);;

let LH_ARCHIVE_SPLIT = prove
 (`!ds more catalog r cap e l.
   lh_archive catalog r cap e (APPEND ds more) l <=>
    ?xs ys. l = APPEND xs ys /\ lh_archive catalog r cap e ds xs /\
       lh_archive catalog r cap (lh_record_run e xs) more ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; LH_ARCHIVE; LET_DEF; LET_END_DEF] THENL
   [MESON_TAC[APPEND; LH_RECORD_RUN]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `CONS (FST (h:lh_tx#(num->num)list),items,
                     MAP (\s. lh_grants s items) (CONS r (SND h))) xs` THEN
    EXISTS_TAC `ys:(lh_tx#lh_item list#(lh_item list)list)list` THEN
    ASM_REWRITE_TAC[APPEND; LH_RECORD_RUN] THEN
    MAP_EVERY EXISTS_TAC [`items:lh_item list`;`xs:(lh_tx#lh_item list#(lh_item list)list)list`] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM (SUBST_ALL_TAC o check (fun th -> is_eq (concl th) &&
       lhs (concl th) = `xs:(lh_tx#lh_item list#(lh_item list)list)list`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_RECORD_RUN]) THEN
    EXISTS_TAC `items:lh_item list` THEN
    EXISTS_TAC `APPEND j (ys:(lh_tx#lh_item list#(lh_item list)list)list)` THEN
    ASM_REWRITE_TAC[APPEND] THEN
    MAP_EVERY EXISTS_TAC [`j:(lh_tx#lh_item list#(lh_item list)list)list`;
                          `ys:(lh_tx#lh_item list#(lh_item list)list)list`] THEN ASM_REWRITE_TAC[]]);;
