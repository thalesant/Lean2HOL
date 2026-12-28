let LH_NODE_PRESENTATION = prove
 (`!catalog ds e m r cap z. lh_source catalog ds e m r cap z <=>
    ?l nodes. lh_archive catalog r cap [] ds l /\ lh_program catalog cap [] l /\
      e = lh_record_run [] l /\ lh_verify_nodes e m r cap nodes /\
      MEM (z,lh_num_goal r z) (MAP FST nodes)`,
  REWRITE_TAC[LH_SOURCE; LH_ADMITTED; LH_ARCHIVE_EXACT] THEN
  MESON_TAC[LH_NODE_EXACT; LH_ARCHIVE_CHECK]);;

let LH_PRESERVE_EQUATION = prove
 (`!k:num->A->bool w v e m r b g x y t.
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w v /\
    lh_derives e m r b (lh_eq g x y t) ==>
    lh_holds k v r g x y t /\
    (!s d. (lh_fits k w r g d <=> lh_fits k v s (lh_tground r g) d) /\
           lh_eval k w r d x = lh_eval k v s d (lh_ground r x) /\
           lh_eval k w r d y = lh_eval k v s d (lh_ground r y) /\
           lh_eval k w r d t = lh_eval k v s d (lh_ground r t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`b:num`;`g:lh_entry list`;
    `x:lh_term`;`y:lh_term`;`t:lh_term`] LH_SUPPORTED_LAW) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[LH_LIVE; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS]; ALL_TAC] THEN
  REWRITE_TAC[LH_SUPPORTED; LH_NUM_FITS; LH_EVAL_GROUND] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `lh_holds (k:num->A->bool) w r g x y t` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_LIVE; LH_RELATIVE]; ASM_MESON_TAC[LH_HOLDS_AGREE]];
    ASM_MESON_TAC[LH_FITS_AGREE; LH_EVAL_AGREE]]);;

let LH_CHECKED_PREFIX = prove
 (`!k:num->A->bool raw handler catalog cap xs ys m r b g x y t nodes.
    oc_sizes k /\ lh_program catalog cap [] (APPEND xs ys) /\
    lh_ax k raw handler [] (lh_initial k) (APPEND xs ys) /\
    lh_remaining k raw handler [] (lh_initial k) (APPEND xs ys) /\
    lh_verify_nodes (lh_record_run [] xs) m r b nodes /\
    MEM (lh_eq g x y t,lh_num_goal r (lh_eq g x y t)) (MAP FST nodes)
    ==> let w = lh_build k raw handler [] (lh_initial k) xs in
        let v = lh_build k raw handler [] (lh_initial k) (APPEND xs ys) in
        lh_holds k v r g x y t /\
        (!s d. (lh_fits k w r g d <=> lh_fits k v s (lh_tground r g) d) /\
           lh_eval k w r d x = lh_eval k v s d (lh_ground r x) /\
           lh_eval k w r d y = lh_eval k v s d (lh_ground r y) /\
           lh_eval k w r d t = lh_eval k v s d (lh_ground r t))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_PRESERVE_EQUATION THEN
  MAP_EVERY EXISTS_TAC [`lh_record_run [] xs`;`m:num`;`b:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`catalog:lh_item list->lh_role->num->lh_term->bool`;`cap:num`;
    `xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `ys:(lh_tx#lh_item list#(lh_item list)list)list`] LH_MIXED_PREFIX) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_NODE_EXACT]);;
