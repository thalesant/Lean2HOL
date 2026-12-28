let LH_AGREES_SMALLER = prove
 (`!w:lh_symbol->A list->A v e a.
   lh_agrees (lh_vocab (lh_record_out e a)) w v ==> lh_agrees (lh_vocab e) w v`,
  REWRITE_TAC[LH_AGREES; LH_OUT_CONTRIBUTION] THEN MESON_TAC[SUBSET; LH_VOCAB_APPEND]);;

let LH_PLAIN_RUN = prove
 (`!l k:num->A->bool raw handler catalog cap e w.
    oc_sizes k /\ lh_live k e w /\ lh_ordinary_env e /\
    lh_program catalog cap e l /\ lh_ax k raw handler e w l /\ ALL lh_plain_record l
    ==> lh_live k (lh_record_run e l) (lh_build k raw handler e w l) /\
        lh_ordinary_env (lh_record_run e l) /\ lh_agrees (lh_vocab e) w (lh_build k raw handler e w l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROGRAM; LH_AX; ALL; LH_RECORD_RUN; LH_BUILD;
    LH_AGREES_REFL] THENL [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`e:lh_item list`;`w:lh_symbol->A list->A`;
    `h:lh_tx#lh_item list#(lh_item list)list`;`catalog:lh_item list->lh_role->num->lh_term->bool`;
    `cap:num`] LH_PLAIN_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_live (k:num->A->bool) (lh_record_out e h) (lh_advance k raw handler e w h)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LH_LIVE; LH_ORDINARY_REALIZATION];
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
     `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
                lh_symbol->A list->A`;`catalog:lh_item list->lh_role->num->lh_term->bool`;
     `cap:num`;`lh_record_out e h`;`lh_advance (k:num->A->bool) raw handler e w h`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_AGREES_SMALLER; LH_AGREES_TRANS]]);;

let LH_LIVE_SIGNATURE = prove
 (`!k:num->A->bool e w m r cap. lh_live k e w ==>
    let js = CONS (lh_use_req (lh_vocab e) e m cap) (lh_manifest e) in
      lh_covers e m cap js /\ ALL (lh_supported (lh_vocab e) r) js /\ lh_signature k w r js`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_LIVE; LH_SIGNATURE; LH_REALIZATION;
              LH_SUPPORTED; ALL; SUBSET_REFL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~MEM lh_templates e` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL (lh_meets (k:num->A->bool) w r) (lh_manifest e)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LH_SIGNATURE] THEN ASM_MESON_TAC[LH_MANIFEST_VALUES];
    ASM_SIMP_TAC[LH_MANIFEST_COVERS] THEN
    REWRITE_TAC[GSYM ALL_MEM; LH_MANIFEST_MEM] THEN
    ASM_MESON_TAC[LH_PREPARED; LH_ENV_SUPPORT]]);;

let LH_PLAIN_PREFIX = prove
 (`!k:num->A->bool raw handler catalog cap xs ys.
    oc_sizes k /\ lh_program catalog cap [] (APPEND xs ys) /\
    lh_ax k raw handler [] (lh_initial k) (APPEND xs ys) /\ ALL lh_plain_record (APPEND xs ys)
    ==> let e = lh_record_run [] xs and w = lh_build k raw handler [] (lh_initial k) xs in
        lh_live k e w /\ lh_agrees (lh_vocab e) w
                    (lh_build k raw handler [] (lh_initial k) (APPEND xs ys))`,
  REWRITE_TAC[LH_PROGRAM_APPEND; LH_FOLD_APPEND; ALL_APPEND; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`catalog:lh_item list->lh_role->num->lh_term->bool`;
    `cap:num`;`[]:lh_item list`;`lh_initial (k:num->A->bool)`] LH_PLAIN_RUN) THEN
  ASM_REWRITE_TAC[LH_LIVE_EMPTY] THEN STRIP_TAC THEN ASM_MESON_TAC[LH_PLAIN_RUN]);;

let LH_PLAIN_SOUND = prove
 (`!k:num->A->bool raw handler catalog cap l.
    oc_sizes k /\ lh_program catalog cap [] l /\
    lh_ax k raw handler [] (lh_initial k) l /\ ALL lh_plain_record l
    ==> let e = lh_record_run [] l and w = lh_build k raw handler [] (lh_initial k) l in
        !m r b g x y t. lh_derives e m r b (lh_eq g x y t) ==> lh_holds k w r g x y t`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_live (k:num->A->bool) (lh_record_run [] l) (lh_build k raw handler [] (lh_initial k) l)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
      `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`catalog:lh_item list->lh_role->num->lh_term->bool`;`cap:num`;
      `l:(lh_tx#lh_item list#(lh_item list)list)list`;`[]:(lh_tx#lh_item list#(lh_item list)list)list`]
      LH_PLAIN_PREFIX) THEN ASM_REWRITE_TAC[APPEND_NIL; LET_DEF; LET_END_DEF] THEN MESON_TAC[];
    ASM_MESON_TAC[LH_LIVE; LH_RELATIVE]]);;
