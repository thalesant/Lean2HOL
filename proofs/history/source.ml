let LH_PLAIN_INDEPENDENT = prove
 (`!l k:num->A->bool raw f g e w. ALL lh_plain_record l ==>
     lh_build k raw f e w l = lh_build k raw g e w l /\
     (lh_ax k raw f e w l <=> lh_ax k raw g e w l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; LH_BUILD; LH_AX] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PLAIN]) THEN
  SUBGOAL_THEN `lh_advance (k:num->A->bool) raw f e w h = lh_advance k raw g e w h`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[LH_ADVANCE; LH_DECIDE]; ASM_MESON_TAC[]]);;

let LH_PLAIN_ARCHIVE = prove
 (`!catalog ds r cap e l. lh_archive catalog r cap e ds l /\
    ALL (\d. ?c n a b. FST d = lh_ordinary c n a b) ds ==> ALL lh_plain_record l`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP LH_ARCHIVE_CHECK) MP_TAC) THEN
  FIRST_X_ASSUM (MP_TAC o AP_TERM `ALL (\t. ?c n a b. t = lh_ordinary c n a b)`) THEN
  REWRITE_TAC[ALL_MAP; o_DEF; GSYM ALL_MEM; LH_PLAIN] THEN MESON_TAC[]);;

(* The extracted list is chosen before k, raw and the use judgments. *)
let LH_PLAIN_SOURCE = prove
 (`!catalog ds r cap e. lh_admitted catalog r cap ds e /\
   ALL (\d. ?c n a b. FST d = lh_ordinary c n a b) ds ==>
   ?l. lh_archive catalog r cap [] ds l /\ lh_program catalog cap [] l /\
       e = lh_record_run [] l /\ ALL lh_plain_record l /\
       (!k:num->A->bool raw handler. oc_sizes k /\ lh_ax k raw handler [] (lh_initial k) l ==>
         let w = lh_build k raw handler [] (lh_initial k) l in
         lh_live k e w /\
         (!m s b g x y t. lh_derives e m s b (lh_eq g x y t) ==> lh_holds k w s g x y t) /\
         (!xs ys. l = APPEND xs ys ==>
            lh_agrees (lh_vocab (lh_record_run [] xs))
               (lh_build k raw handler [] (lh_initial k) xs) w))`,
  REWRITE_TAC[LH_ADMITTED; LH_ARCHIVE_EXACT; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `l:(lh_tx#lh_item list#(lh_item list)list)list` THEN
  SUBGOAL_THEN `lh_program catalog cap [] l /\ ALL lh_plain_record l` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_ARCHIVE_CHECK; LH_PLAIN_ARCHIVE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_live (k:num->A->bool) (lh_record_run [] l)
                     (lh_build k raw handler [] (lh_initial k) l)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`catalog:lh_item list->lh_role->num->lh_term->bool`;`cap:num`;
      `l:(lh_tx#lh_item list#(lh_item list)list)list`;`[]:(lh_tx#lh_item list#(lh_item list)list)list`]
      LH_PLAIN_PREFIX) THEN ASM_REWRITE_TAC[APPEND_NIL; LET_DEF; LET_END_DEF] THEN MESON_TAC[];
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[LH_LIVE; LH_RELATIVE]; ALL_TAC]] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`catalog:lh_item list->lh_role->num->lh_term->bool`;`cap:num`;
    `xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `ys:(lh_tx#lh_item list#(lh_item list)list)list`] LH_PLAIN_PREFIX) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[]);;
