(* The copy predicate in the history proof includes the entire unused
   tail of num. Give it an empty domain and an unmistakable head. *)
let LH_PAD_CATALOGUE = prove
 (`!k:num->A->bool w r d c prefix D l g.
    (!a. l <= a ==> D a = {}) /\
    (!a. c a /\ a < l ==> ?f us x xs.
       prefix a = lh_call f us (CONS x xs) /\
       !js. js IN D a ==>
         lh_to_prop k (lh_eval k w r d (lh_const_tm f us))
           (APPEND (MAP (lh_eval k w r d) (CONS x xs)) js))
    ==> lh_catalogue k (lh_eval k w r d) c
          (\a. if a < l then prefix a else lh_call g [] [lh_var 0]) D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_CATALOGUE_TYPED THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN ASM_CASES_TAC `a:num < l` THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`g:num`;`[]:lh_level list`;`lh_var 0`;`[]:lh_term list`] THEN
  ASM_SIMP_TAC[GSYM NOT_LT; NOT_IN_EMPTY] THEN
  SUBGOAL_THEN `(D:num->A list->bool) a = {}` ASSUME_TAC THENL
   [ASM_MESON_TAC[NOT_LT]; ASM_REWRITE_TAC[NOT_IN_EMPTY]]);;

let LH_PAD_NO_MATCH = prove
 (`!l g prefix b t.
    lh_absent [g] t /\
    (if b < l then prefix b else lh_call g [] [lh_var 0]) = t
    ==> b < l /\ prefix b = t`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[LH_CALL; LH_APPS; LH_ABSENT; MEM]);;
