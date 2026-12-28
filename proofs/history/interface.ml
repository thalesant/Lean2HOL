(* Independent declaration checks need not share the caller's first
   assignment. Keep the checked program fixed before raw and judgments. *)
let LH_PROGRAM_INTERFACE = prove
 (`!k:num->A->bool handler.
    oc_sizes k /\ (!raw cap. ?invp. lh_preserves_history k handler raw cap invp)
    ==> !l cap. lh_program lh_catalog cap [] l
    ==> !raw. lh_ax k raw handler [] (lh_initial k) l ==>
         let e = lh_record_run [] l in
         let w = lh_build k raw handler [] (lh_initial k) l in
         lh_live k e w /\
         (!m s b g x y t. lh_derives e m s b (lh_eq g x y t) ==> lh_holds k w s g x y t) /\
         (!xs ys. l = APPEND xs ys ==>
            lh_agrees (lh_vocab (lh_record_run [] xs))
               (lh_build k raw handler [] (lh_initial k) xs) w)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`raw:lh_symbol->A`;`cap:num`]) THEN
  DISCH_THEN(X_CHOOSE_TAC
    `invp:(lh_tx#lh_item list#(lh_item list)list)list->lh_item list->(lh_symbol->A list->A)->bool`) THEN
  SUBGOAL_THEN `lh_remaining (k:num->A->bool) raw handler [] (lh_initial k) l` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_INVARIANT_RUN THEN MAP_EVERY EXISTS_TAC [`cap:num`;
    `invp:(lh_tx#lh_item list#(lh_item list)list)list->lh_item list->(lh_symbol->A list->A)->bool`;
    `[]:(lh_tx#lh_item list#(lh_item list)list)list`] THEN
    ASM_REWRITE_TAC[LH_LIVE_EMPTY; LH_INDEXED; MEM] THEN ASM_MESON_TAC[LH_PRESERVES_HISTORY];
    ALL_TAC] THEN
  SUBGOAL_THEN `lh_live (k:num->A->bool) (lh_record_run [] l)
                     (lh_build k raw handler [] (lh_initial k) l)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`lh_catalog`;`cap:num`;
      `l:(lh_tx#lh_item list#(lh_item list)list)list`;`[]:(lh_tx#lh_item list#(lh_item list)list)list`]
      LH_MIXED_PREFIX) THEN ASM_REWRITE_TAC[APPEND_NIL; LET_DEF; LET_END_DEF] THEN MESON_TAC[];
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[LH_LIVE; LH_RELATIVE]; ALL_TAC]] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`lh_catalog`;`cap:num`;
    `xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `ys:(lh_tx#lh_item list#(lh_item list)list)list`] LH_MIXED_PREFIX) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[]);;

(* The checked foreign call in LH_FOREIGN_CALL uses r 0 = 1.
   Its actual one-grant record cannot be a schedule at that r. *)
let LH_FOREIGN_SCHEDULE = prove
 (`!ds catalog r cap. r 0 = 1
    ==> ~lh_archive catalog r cap [] ds [lh_level_record]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ARCHIVE; LET_DEF; LET_END_DEF;
    LH_LEVEL_RECORD; CONS_11; NOT_CONS_NIL; PAIR_EQ; MAP] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `~(lh_grants r [lh_sig 4 1 (lh_sort_tm (lh_param 0))] = [lh_checked 4 [0]])`
    MP_TAC THENL
   [ASM_REWRITE_TAC[LH_GRANTS; ITLIST; APPEND; LH_GRANT; LH_FORMAL_KEY; num_CONV `1`;
      list_of_seq; CONS_11; injectivity "lh_item"; NOT_SUC];
    MESON_TAC[]]);;

(* An explicit conditional boundary. The open premise is one local
   preservation proof per raw table and ceiling, uniform in the prefix. *)
let LH_HISTORY_INTERFACE = prove
 (`!k:num->A->bool handler.
    oc_sizes k /\ (!raw cap. ?invp. lh_preserves_history k handler raw cap invp)
    ==> !ds r cap e. lh_admitted lh_catalog r cap ds e
    ==> ?l. lh_archive lh_catalog r cap [] ds l /\ lh_program lh_catalog cap [] l /\
       e = lh_record_run [] l /\
       (!raw. lh_ax k raw handler [] (lh_initial k) l ==>
         let w = lh_build k raw handler [] (lh_initial k) l in
         lh_live k e w /\
         (!m s b g x y t. lh_derives e m s b (lh_eq g x y t) ==> lh_holds k w s g x y t) /\
         (!xs ys. l = APPEND xs ys ==>
            lh_agrees (lh_vocab (lh_record_run [] xs))
               (lh_build k raw handler [] (lh_initial k) xs) w))`,
  REWRITE_TAC[LH_ADMITTED; LH_ARCHIVE_EXACT; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `l:(lh_tx#lh_item list#(lh_item list)list)list` THEN
  SUBGOAL_THEN `lh_program lh_catalog cap [] l` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_ARCHIVE_CHECK]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`] LH_PROGRAM_INTERFACE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`cap:num`]) THEN
  ASM_REWRITE_TAC[]);;
