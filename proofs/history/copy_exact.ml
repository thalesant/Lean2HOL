(* The fixed arguments may be terms in a larger scope. The fields and
   result indices are arbitrary semantic values. *)
let LH_EXACT_CALL = new_definition
 `lh_exact_call (k:num->A->bool) y r d f j us args <=>
    let E = lh_eval k y r d and a = EL j (lh_ctors f) in
    let l = lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) in
    !ix ys. SND (lh_ctor_meaning k y (lh_leval r o lh_actuals us)
                   (E o lh_feed lh_var args) a) ix ys ==>
      let t = lh_run_args k (E (lh_call (lh_name f) us args)) ix in
      lh_run_args k (E (lh_call (lh_cname a) us args)) ys = lh_make k l t j ys /\
      lh_make k l t j ys IN lh_el k t`;;

let LH_SITE_CALL = prove
 (`!k:num->A->bool w v y e b cap fs ps h f j c qs ds js r d us args u.
    let m = LENGTH us in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    list_of_seq b m = MAP (lh_leval r) us /\
    y (lh_global c (list_of_seq b m)) [] = lh_constructor k v m b h f j (lh_con c qs ds js) /\
    lh_walk_fields k w b (\i. lh_star k) ps (MAP (lh_eval k y r d) args) u /\
    (!i. i < LENGTH (lh_pars f) ==> lh_eval k y r d (lh_feed lh_var args i) = u i)
    ==> lh_exact_call k y r d f j us args`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_EXACT_CALL] THEN REPEAT GEN_TAC THEN
  ABBREV_TAC `m = LENGTH (us:lh_level list)` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_ACCESS)) THEN
  FIRST_ASSUM(ASSUME_TAC o el 8 o CONJUNCTS o
    GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  SUBGOAL_THEN `lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) = lh_leval b h` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_SELECTED_HEIGHT]; ALL_TAC] THEN
  let site = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`b:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;
    `h:lh_level`;`f:lh_family`;`j:num`;`c:num`;`qs:lh_entry list`;`ds:lh_entry list`;
    `js:lh_term list`] in
  let args0 = fst(chop_list 3 site) @ [`y:lh_symbol->A list->A`] @ snd(chop_list 3 site) in
  MP_TAC(ISPECL (args0 @ [`lh_leval r o lh_actuals us`;
    `lh_eval (k:num->A->bool) y r d o lh_feed lh_var args`;`u:num->A`]) LH_SITE_MEANING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[LH_ARGUMENT_KEY]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MAP_EVERY X_GEN_TAC [`ix:A list`;`ys:A list`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (args0 @ [`MAP (lh_eval (k:num->A->bool) y r d) args`;`u:num->A`;
    `ix:A list`;`ys:A list`]) (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_EXACT)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[LH_RUN_APPEND; LH_RUN_CALL] THEN
  REWRITE_TAC[ASSUME `EL j (lh_ctors f) = lh_con c qs ds js`; LH_CNAME;
    ASSUME `lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) = lh_leval b h`;
    ASSUME `list_of_seq b m = MAP (lh_leval r) us`]);;

let LH_KEPT_EXACT = prove
 (`!k:num->A->bool y sigs n r bound g d f j us args t.
    ~MEM lh_templates sigs /\ lh_keeps_ctor k y sigs f j /\
    lh_decl sigs n r bound (lh_cname (EL j (lh_ctors f))) us t /\
    lh_k52 sigs n r bound g us args f /\
    lh_realization k y sigs n r bound /\ lh_fits k y r g d
    ==> lh_exact_call k y r d f j us args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`sigs:lh_item list`;
    `f:lh_family`;`j:num`;`n:num`;`r:num->num`;`bound:num`;`us:lh_level list`;`t:lh_term`]
      LH_KEPT_CALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBST_ALL_TAC(GSYM (ASSUME `LENGTH (us:lh_level list) = m`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_SITE_HEADER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`w:lh_symbol->A list->A`;
    `sigs:lh_item list`;`e:lh_item list`;`n:num`;`r:num->num`;`bound:num`;`g:lh_entry list`;
    `us:lh_level list`;`args:lh_term list`;`f:lh_family`;`d:num->A`;`b:num->num`;
    `cap:num`;`ps:lh_entry list`;`h:lh_level`] LH_K52_WALK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_CALL) THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;`e:lh_item list`;
    `b:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`c:num`;
    `qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`;`u:num->A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_K52]);;

let LH_COPY_EXACT = prove
 (`!k:num->A->bool y l cap sigs m r bound ps h fs us qs f j d.
    lh_program lh_catalog cap [] l /\
    lh_same_keys (lh_record_run [] l) sigs /\ ~MEM lh_templates sigs /\
    lh_copy_guards (lh_record_run [] l) sigs m r bound ps h (lh_nested fs us qs) /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\
    lh_keeps_ctor k y sigs f j /\ lh_realization k y sigs m r bound /\
    lh_fits k y r ps d
    ==> lh_exact_call k y r d f j us qs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_KEPT_EXACT THEN
  MAP_EVERY EXISTS_TAC [`sigs:lh_item list`;`m:num`;`bound:num`;`ps:lh_entry list`;
    `lh_inst (lh_actuals us) (lh_con_type (LENGTH us) f (EL j (lh_ctors f)))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_COPY_CTOR_DECL THEN MAP_EVERY EXISTS_TAC
      [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`cap:num`;`ps:lh_entry list`;
       `h:lh_level`;`fs:lh_family list`;`qs:lh_term list`] THEN ASM_SIMP_TAC[MEM_EL];
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [REWRITE_RULE[GSYM ALL_MEM; LET_DEF; LET_END_DEF] LH_COPY_GUARDS]) THEN ASM_MESON_TAC[]]);;
