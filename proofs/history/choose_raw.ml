(* Choose the value when the postulate is encountered. All grants of a
   single record are evaluated against the same predecessor. *)
let LH_CHOOSE_RAW = new_recursive_definition list_RECURSION
 `(!k:num->A->bool handler pick base e w.
     lh_choose_raw k handler pick base e w [] = base) /\
  (!k:num->A->bool handler pick base e w a l.
     lh_choose_raw k handler pick base e w (CONS a l) =
       (\z. if lh_post_key a z then pick e w a z
            else lh_choose_raw k handler pick base (lh_record_out e a)
                   (lh_advance k (pick e w a) handler e w a) l z))`;;

let LH_OFFER_TEST = new_recursive_definition list_RECURSION
 `(!k:num->A->bool handler pick e w. lh_offer_test k handler pick e w [] <=> T) /\
  (!k:num->A->bool handler pick e w a l.
     lh_offer_test k handler pick e w (CONS a l) <=>
       lh_raw_test k w (pick e w a) (lh_contribution a) (FST a) /\
       lh_offer_test k handler pick (lh_record_out e a)
         (lh_advance k (pick e w a) handler e w a) l)`;;

let LH_CHOICE_HEAD = prove
 (`!k:num->A->bool handler pick base e w a l.
     let raw = lh_choose_raw k handler pick base e w (CONS a l) in
     lh_advance k raw handler e w a = lh_advance k (pick e w a) handler e w a /\
     (lh_raw_test k w raw (lh_contribution a) (FST a) <=>
      lh_raw_test k w (pick e w a) (lh_contribution a) (FST a))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC LH_RAW_AT_STEP THEN SIMP_TAC[LH_CHOOSE_RAW]);;

let LH_CHOICE_TAIL = prove
 (`!catalog cap e a l k:num->A->bool handler pick base w.
    lh_program catalog cap e (CONS a l) ==>
    lh_raw_agreement l (lh_choose_raw k handler pick base e w (CONS a l))
       (lh_choose_raw k handler pick base (lh_record_out e a)
          (lh_advance k (pick e w a) handler e w a) l)`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP LH_POST_DISJOINT) THEN
  REWRITE_TAC[LH_RAW_AGREEMENT; LH_CHOOSE_RAW] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let LH_CHOICE_AX = prove
 (`!l catalog cap e k:num->A->bool handler pick base w.
    lh_program catalog cap e l ==>
    (lh_ax k (lh_choose_raw k handler pick base e w l) handler e w l <=>
     lh_offer_test k handler pick e w l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_AX; LH_OFFER_TEST] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP (SPECL [`catalog:lh_item list->lh_role->num->lh_term->bool`;
     `cap:num`;
     `e:lh_item list`;
     `h:lh_tx#lh_item list#(lh_item list)list`;
     `t:(lh_tx#lh_item list#(lh_item list)list)list`;
     `k:num->A->bool`;
     `handler:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`;
     `pick:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A`;
     `base:lh_symbol->A`;
     `w:lh_symbol->A list->A`] LH_CHOICE_TAIL)
     (ASSUME `lh_program catalog cap e (CONS h t)`)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_RAW_PREFIX) THEN
  DISCH_THEN(MP_TAC o SPECL [`k:num->A->bool`;
     `handler:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`;
     `lh_record_out e (h:lh_tx#lh_item list#(lh_item list)list)`;
     `lh_advance (k:num->A->bool) (pick e w h) handler e w h`]) THEN
  STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PROGRAM]) THEN
  ASM_REWRITE_TAC[REWRITE_RULE[LET_DEF;LET_END_DEF] LH_CHOICE_HEAD] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let LH_CHOICE_PREFIX = prove
 (`!xs ys k:num->A->bool handler pick base e w.
    lh_raw_agreement xs (lh_choose_raw k handler pick base e w (APPEND xs ys))
                        (lh_choose_raw k handler pick base e w xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;LH_RAW_AGREEMENT;MEM;LH_CHOOSE_RAW] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_RAW_AGREEMENT]);;

let LH_CHOICE_TABLE = prove
 (`!xs ys k:num->A->bool handler pick base.
    lh_prefix_table k (lh_choose_raw k handler pick base [] (lh_initial k) (APPEND xs ys))
      handler xs =
    lh_prefix_table k (lh_choose_raw k handler pick base [] (lh_initial k) xs)
      handler xs`,
  REWRITE_TAC[LH_PREFIX_TABLE] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC (GEN_ALL (DISCH_ALL (CONJUNCT1 (UNDISCH (SPEC_ALL LH_RAW_PREFIX))))) THEN
  REWRITE_TAC[LH_CHOICE_PREFIX]);;

let LH_CHOICE_DEFAULT = prove
 (`!l k:num->A->bool handler pick base e w z.
    (!a. MEM a l ==> ~lh_post_key a z)
    ==> lh_choose_raw k handler pick base e w l z = base z`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;LH_CHOOSE_RAW] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;
