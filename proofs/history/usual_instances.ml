let LH_INV_AT_END = prove
 (`!k:num->A->bool raw cap l.
    oc_sizes k /\ lh_program lh_catalog cap [] l /\
    lh_ax k raw (lh_concrete_handler k) [] (lh_initial k) l
    ==> lh_history_inv k raw cap l (lh_record_run [] l)
          (lh_prefix_table k raw (lh_concrete_handler k) l)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SPECL
    [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`[]:(lh_tx#lh_item list#(lh_item list)list)list`]
    o CONJUNCT2 o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_FACTS)) THEN
  REWRITE_TAC[APPEND_NIL] THEN MESON_TAC[]);;

let LH_USUAL_INSTANCES = prove
 (`!k:num->A->bool base cap l.
    let h = lh_concrete_handler k and raw = lh_usual_raw k base l in
    oc_sizes k /\ lh_program lh_catalog cap [] l
    ==> (lh_ax k raw h [] (lh_initial k) l <=>
         !xs a ys. let e = lh_record_run [] xs and w = lh_prefix_table k raw h xs in
           l = APPEND xs (CONS a ys) ==>
             lh_test_subset k (\e a z. ~lh_usual_key e a z) base w e a)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_USUAL_RAW] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_SELECTIVE_AX) THEN
  MAP_EVERY EXISTS_TAC [`lh_catalog`;`cap:num`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_USUAL_TEST THEN
  MAP_EVERY EXISTS_TAC [`lh_chosen_raw k (lh_concrete_handler k) lh_usual_key
                              (lh_usual_provide (k:num->A->bool)) base l`;
    `cap:num`;`xs:(lh_tx#lh_item list#(lh_item list)list)list`] THEN
  MATCH_MP_TAC LH_INV_AT_END THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_MESON_TAC[LH_PROGRAM_APPEND]);;

(* This premise inspects only source records, including the names and
   granted instances of the inductives used in the three telescopes. *)
let LH_ONLY_USUAL = new_definition
 `lh_only_usual l <=>
    !xs a ys z. l = APPEND xs (CONS a ys) /\ lh_post_key a z
                ==> lh_usual_key (lh_record_run [] xs) a z`;;

let LH_NO_EXTRA_TESTS = prove
 (`!k:num->A->bool base cap l.
    oc_sizes k /\ lh_program lh_catalog cap [] l /\ lh_only_usual l
    ==> lh_ax k (lh_usual_raw k base l) (lh_concrete_handler k) [] (lh_initial k) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`base:lh_symbol->A`;`cap:num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`] LH_USUAL_INSTANCES) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;LH_TEST_SUBSET] THEN
  DISCH_THEN(fun p -> MATCH_MP_TAC (snd(EQ_IMP_RULE p))) THEN
  ASM_MESON_TAC[LH_ONLY_USUAL;LH_POST_KEY]);;

let LH_USUAL_PROGRAM = prove
 (`!k:num->A->bool cap l.
    let h = lh_concrete_handler k and raw = lh_usual_raw k (\z. lh_bot k) l in
    let e = lh_record_run [] l and w = lh_prefix_table k raw h l in
    oc_sizes k /\ lh_program lh_catalog cap [] l /\ lh_only_usual l
    ==> lh_history_inv k raw cap l e w /\ lh_live k e w /\
        (!m r b g x y t. lh_derives e m r b (lh_eq g x y t) ==> lh_holds k w r g x y t) /\
        (!xs ys. l = APPEND xs ys ==>
          let u = lh_prefix_table k raw h xs in
          lh_history_inv k raw cap xs (lh_record_run [] xs) u /\
          lh_agrees (lh_vocab (lh_record_run [] xs)) u w)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun p ->
    let ax = MATCH_MP (ISPECL [`k:num->A->bool`;`\z:lh_symbol. lh_bot (k:num->A->bool)`] LH_NO_EXTRA_TESTS) p in
    let pre = CONJ (CONJUNCT1 p) (CONJ (el 1 (CONJUNCTS p)) ax) in
    let inv = MATCH_MP LH_INV_AT_END pre in
    let facts = CONJUNCTS(MATCH_MP LH_HISTORY_INV_ELIM inv) in
    MATCH_ACCEPT_TAC(end_itlist CONJ [inv;el 5 facts;last facts;CONJUNCT2
       (MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_FACTS) pre)])));;
