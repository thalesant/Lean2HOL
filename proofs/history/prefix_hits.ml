(* Adding arguments preserves each discovery in the original prefix.
   No claim is made that its rewritten arguments survive. *)
let LH_TAKE_MORE = prove
 (`!n xs ys:A list. n <= LENGTH xs ==>
    lh_first_n n (APPEND xs ys) = lh_first_n n xs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_FIRST_N] THEN
  GEN_REWRITE_TAC I [LIST_EQ] THEN REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN
  GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `n' < LENGTH (xs:A list)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[EL_LIST_OF_SEQ; EL_APPEND]]);;

let LH_VISIT_MORE = prove
 (`!e s p q n f us xs ys zs ws h.
    MEM h (FST (lh_visit e s p q n f us xs ys))
    ==> MEM h (FST (lh_visit e s p q n f us (APPEND xs zs) ws))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST; MEM] THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  ASM_SIMP_TAC[LH_TAKE_MORE; LENGTH_APPEND; MEM; ARITH_RULE `a <= b ==> a <= b + c`]);;

let LH_WALK_MORE = prove
 (`!t e s p q n xs ys zs ws h.
    MEM h (FST (lh_walk e s p q n xs ys t))
    ==> MEM h (FST (lh_walk e s p q n (APPEND xs zs) ws t))`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_WALK; LH_PAIR_WALK; LET_DEF; LET_END_DEF; FST; MEM_APPEND; MEM;
    GSYM (CONJUNCT2 APPEND)] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_VISIT_MORE]);;

let LH_WALK_PREFIX_HITS = prove
 (`!zs e s p q n t h.
    MEM h (FST (lh_walk e s p q n [] [] t))
    ==> MEM h (FST (lh_walk e s p q n [] [] (lh_apps t zs)))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_APPS] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[LH_WALK; LET_DEF; LET_END_DEF; FST; MEM_APPEND] THEN DISJ1_TAC THEN
  MP_TAC(SPECL [`t':lh_term`; `e:lh_item list`; `s:num list`; `p:lh_level list#num`;
    `q:lh_instance->num->num`; `n:num`; `[]:lh_term list`; `[]:lh_term list`;
    `[h:lh_term]`] LH_WALK_MORE) THEN REWRITE_TAC[APPEND] THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
