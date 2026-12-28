let LH_OTHER_TESTS = new_definition
 `lh_other_tests (k:num->A->bool) base l <=>
    !xs a ys. l = APPEND xs (CONS a ys) ==>
      lh_test_subset k (\e a z. ~lh_usual_key e a z) base
        (lh_prefix_table k (lh_usual_raw k base l) (lh_concrete_handler k) xs)
        (lh_record_run [] xs) a`;;

let LH_CHECKED_INTERPRETATION = prove
 (`!k:num->A->bool cap l base.
    let raw = lh_usual_raw k base l and h = lh_concrete_handler k in
    let e = lh_record_run [] l and w = lh_prefix_table k raw h l in
    oc_sizes k /\ lh_program lh_catalog cap [] l /\ (lh_only_usual l \/ lh_other_tests k base l)
    ==> lh_interpretation k e w /\ lh_history_inv k raw cap l e w /\
        (!xs ys. l = APPEND xs ys ==>
          let u = lh_prefix_table k raw h xs and old = lh_record_run [] xs in
          lh_interpretation k old u /\ lh_history_inv k raw cap xs old u /\
          lh_agrees (lh_vocab old) u w)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `lh_ax k (lh_usual_raw k base l) (lh_concrete_handler (k:num->A->bool))
                 [] (lh_initial k) l` ASSUME_TAC THENL
   [FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [MATCH_MP_TAC LH_NO_EXTRA_TESTS THEN EXISTS_TAC `cap:num` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:num->A->bool`;`base:lh_symbol->A`;`cap:num`;
        `l:(lh_tx#lh_item list#(lh_item list)list)list`] LH_USUAL_INSTANCES) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[LH_OTHER_TESTS]) THEN
      ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_usual_raw (k:num->A->bool) base l`;`cap:num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`] LH_INV_AT_END) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_usual_raw (k:num->A->bool) base l`;`cap:num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`] LH_HISTORY_FACTS) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN MESON_TAC[LH_HISTORY_COROLLARIES]);;

(* No condition on raw values is required in the first alternative.
   In particular base may be the constant bottom table. *)
let LH_ADMITTED_INTERPRETATION = prove
 (`!k:num->A->bool. oc_sizes k
    ==> !ds r cap e. lh_admitted lh_catalog r cap ds e
    ==> ?l. lh_archive lh_catalog r cap [] ds l /\ lh_program lh_catalog cap [] l /\
        e = lh_record_run [] l /\
        !base. let raw = lh_usual_raw k base l and h = lh_concrete_handler k in
        let w = lh_prefix_table k raw h l in
        lh_only_usual l \/ lh_other_tests k base l
    ==> lh_interpretation k e w /\ lh_history_inv k raw cap l e w /\
        (!xs ys. l = APPEND xs ys ==>
          let u = lh_prefix_table k raw h xs and old = lh_record_run [] xs in
          lh_interpretation k old u /\ lh_history_inv k raw cap xs old u /\
          lh_agrees (lh_vocab old) u w)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN GEN_TAC THEN
  DISCH_THEN(fun sized -> ASSUME_TAC sized THEN MP_TAC(MATCH_MP LH_ADMITTED_SOUND sized)) THEN
  DISCH_THEN(fun sound -> REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP sound)) THEN
  EXISTS_TAC `l:(lh_tx#lh_item list#(lh_item list)list)list` THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_CHECKED_INTERPRETATION) THEN
  ASM_REWRITE_TAC[]);;
