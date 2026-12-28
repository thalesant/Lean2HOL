(* No public item column or grant vectors are supplied here. Each
   original validation can present its output independently. *)
let LH_WR_EXTENSION = prove
 (`!tx catalog e s cap out. lh_submitted_tx catalog e s cap tx out
    ==> out = APPEND e (lh_wr_public_items tx)`,
  MATCH_MP_TAC LH_TX_INDUCT THEN
  REWRITE_TAC[LH_WR_TRANSACTION; LH_WR_INSTALL; LH_DESIGNATE; LH_WR_PUBLIC_ITEMS;
              LET_DEF; LET_END_DEF; GSYM APPEND_ASSOC] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let LH_WR_NODE = new_definition
 `lh_wr_node (d:lh_tx#(num->num)#(num->num)list) =
    (FST d,lh_wr_public_items (FST d),CONS (FST (SND d)) (SND (SND d)))`;;

let LH_WR_VALIDATIONS = new_recursive_definition list_RECURSION
 `(!catalog cap e. lh_wr_validations catalog cap e [] <=> T) /\
  (!catalog cap e d ds. lh_wr_validations catalog cap e (CONS d ds) <=>
     (!s. s = FST (SND d) \/ MEM s (SND (SND d))
          ==> ?out. lh_submitted_tx catalog e s cap (FST d) out) /\
     lh_wr_validations catalog cap (APPEND e (lh_wr_items (lh_wr_node d))) ds)`;;

let LH_WR_MERGE = prove
 (`!d catalog cap e.
    lh_wr_step catalog cap e (lh_wr_node d) <=>
      !s. s = FST (SND d) \/ MEM s (SND (SND d))
          ==> ?out. lh_submitted_tx catalog e s cap (FST d) out`,
  REWRITE_TAC[LH_WR_STEP; LH_WR_NODE; FST; SND; GSYM ALL_MEM; MEM; NOT_CONS_NIL] THEN
  MESON_TAC[LH_WR_EXTENSION]);;

let LH_WR_EXTRACT = prove
 (`!ds catalog cap e. lh_wr_validations catalog cap e ds <=>
    lh_wr_history catalog cap e (MAP lh_wr_node ds)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; LH_WR_HISTORY; LH_WR_VALIDATIONS; LH_WR_MERGE]);;

let LH_WR_FAMILY = prove
 (`!ds txs catalog m fs g a.
    (!s. MAP FST (ds s) = txs /\
         ?b. lh_wr_validations catalog b [] (ds s) /\
           lh_has (lh_derives
              (APPEND (lh_wr_run [] (MAP lh_wr_node (ds s))) (lh_permit s (lh_headers m fs)))
              m s b) g a (lh_sort_tm lh_zero))
    ==> !r. lh_wr_status
             (APPEND (lh_wr_run [] (MAP lh_wr_node (ds r))) (lh_permit r (lh_headers m fs)))
             m r g a`,
  REPEAT GEN_TAC THEN MP_TAC(ISPECL
    [`\s:num->num. MAP lh_wr_node (ds s)`; `txs:lh_tx list`;
     `catalog:lh_item list->lh_role->num->lh_term->bool`; `m:num`;
     `fs:lh_family list`; `g:lh_entry list`; `a:lh_term`] LH_SOURCE_STATUS) THEN
  REWRITE_TAC[LH_WR_EXPANDED; LH_WR_EXTRACT; GSYM MAP_o] THEN
  SUBGOAL_THEN `FST o lh_wr_node = (FST:(lh_tx#(num->num)#(num->num)list)->lh_tx)`
     (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; LH_WR_NODE; FST]);;

let LH_VALIDATED_HISTORY = prove
 (`!k:num->A->bool raw cap ds.
    let l = MAP lh_wr_node ds in
    oc_sizes k /\ lh_wr_validations lh_catalog cap [] ds /\ lh_wr_tests k raw l
    ==> lh_interpretation k (lh_wr_run [] l) (lh_wr_table k raw l) /\
        (!xs ys. ds = APPEND xs ys ==>
          let old = lh_wr_run [] (MAP lh_wr_node xs) in
          let u = lh_wr_table k raw (MAP lh_wr_node xs) in
          lh_interpretation k old u /\ lh_agrees (lh_vocab old) u (lh_wr_table k raw l))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_WR_EXTRACT] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_FULL_HISTORY) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `b:num` (MP_TAC o SPEC `b:num` o CONJUNCT2))) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`MAP lh_wr_node xs`; `MAP lh_wr_node ys`]) THEN
  ASM_REWRITE_TAC[MAP_APPEND] THEN SIMP_TAC[]);;
