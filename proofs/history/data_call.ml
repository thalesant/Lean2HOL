(* Explicit statement of the induction result at one installation.
   The argument lists may be chosen long after the block was installed. *)
let LH_DATA_AT = new_definition
 `lh_data_at (k:num->A->bool) y old n b bound fs wide vs <=>
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k y old n b bound fs wide ps h vs in
    let l = lh_leval b h in
    !xs d w f js.
      0 < l /\ lh_walk_fields k y b (\j. lh_star k) ps xs d /\
      lh_agrees (lh_vocab (APPEND old (lh_permit b (lh_headers n fs)))) v w /\
      MEM f fs /\ lh_index_spine k (lh_eval k y b) d (lh_indices f) js
      ==> ?a. lh_local_laws k l (lh_family k (lh_name f) (list_of_seq b n) 0 l) xs js
                (lh_ctor_meanings k w b d f)
                (lh_run_args k (w (lh_global (lh_name f) (list_of_seq b n)) []) (APPEND xs js)) a`;;

let LH_DATA_CALL = prove
 (`!k:num->A->bool y old b bound fs wide vs v w sigs m r cap ps h d us qs u f js.
    let xs = MAP (lh_eval k v r d) qs and l = lh_leval r h in
    lh_data_at k y old (LENGTH us) b bound fs wide vs /\
    lh_check_families old (LENGTH us) b bound fs (lh_pars (HD fs)) (lh_height (HD fs)) /\
    lh_agrees (lh_vocab (APPEND old (lh_permit b (lh_headers (LENGTH us) fs))))
      (lh_root_table k y old (LENGTH us) b bound fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs) w /\
    lh_walk_fields k y b (\j. lh_star k) (lh_pars (HD fs)) xs u /\
    lh_walk_fields k y b (\j. lh_star k) (lh_pars f) xs u /\
    MEM f fs /\ lh_index_spine k (lh_eval k y b) u (lh_indices f) js /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\ 0 < l /\
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) v w /\
    lh_k52 sigs m r cap ps us qs f /\ lh_q1 r h (lh_special ps us qs f)
    ==> ?a. lh_local_laws k l (lh_family k (lh_name f) (MAP (lh_leval r) us) 0 l) xs js
          (lh_ctor_meanings k w (lh_leval r o lh_actuals us) (lh_eval k w r d o lh_feed lh_var qs) f)
          (lh_run_args k (lh_eval k w r d (lh_call (lh_name f) us qs)) js) a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_leval b (lh_height (HD fs)) = lh_leval r h` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_OWNER_HEIGHT]; ALL_TAC] THEN
  SUBGOAL_THEN `MAP (lh_eval (k:num->A->bool) v r d) qs = MAP (lh_eval k w r d) qs` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_K52_ARGUMENTS]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_ctor_meanings (k:num->A->bool) w (lh_leval r o lh_actuals us)
      (lh_eval k w r d o lh_feed lh_var qs) f = lh_ctor_meanings k w b u f` SUBST1_TAC THENL
   [MATCH_MP_TAC LH_OWNER_CTORS THEN
    MAP_EVERY EXISTS_TAC [`v:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;`old:lh_item list`;
      `bound:num`;`fs:lh_family list`;`lh_pars (HD fs)`;`lh_height (HD fs)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_K52]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`MAP (lh_eval (k:num->A->bool) v r d) qs`;`u:num->A`;
    `w:lh_symbol->A list->A`;`f:lh_family`;`js:A list`] o
    GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_DATA_AT]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[LH_RUN_CALL; LH_RUN_APPEND]]);;
