(* A source record retains the original written transaction, its public
   items and the separate level assignments of its validation nodes. *)
let LH_WR_STEP = new_definition
 `lh_wr_step catalog cap e (a:lh_tx#lh_item list#(num->num)list) <=>
    ~(SND (SND a) = []) /\
    ALL (\s. lh_submitted_tx catalog e s cap (FST a) (APPEND e (FST (SND a))))
        (SND (SND a))`;;

let LH_WR_ITEMS = new_definition
 `lh_wr_items (a:lh_tx#lh_item list#(num->num)list) =
    APPEND (FST (SND a)) (lh_concat_map (\s. lh_grants s (FST (SND a))) (SND (SND a)))`;;

let LH_WR_HISTORY = new_recursive_definition list_RECURSION
 `(!catalog cap e. lh_wr_history catalog cap e [] <=> T) /\
  (!catalog cap e a l. lh_wr_history catalog cap e (CONS a l) <=>
    lh_wr_step catalog cap e a /\ lh_wr_history catalog cap (APPEND e (lh_wr_items a)) l)`;;

let LH_WR_RUN = new_recursive_definition list_RECURSION
 `(!e. lh_wr_run e [] = e) /\
  (!e a l. lh_wr_run e (CONS a l) = lh_wr_run (APPEND e (lh_wr_items a)) l)`;;

let LH_WR_RECORD = new_definition
 `lh_wr_record (a:lh_tx#lh_item list#(num->num)list) =
    (lh_canonical_tx (FST a), FST (SND a),
     MAP (\s. lh_grants s (FST (SND a))) (SND (SND a)))`;;

let LH_WR_OUTPUT = prove
 (`!a e. lh_contribution (lh_wr_record a) = lh_wr_items a /\
           lh_record_out e (lh_wr_record a) = APPEND e (lh_wr_items a)`,
  REWRITE_TAC[LH_WR_RECORD; LH_CONTRIBUTION; LH_RECORD_OUT; LH_WR_ITEMS;
              FST; SND; LH_FLAT_MAP]);;

let LH_WR_PREFIX = prove
 (`!l e. lh_record_run e (MAP lh_wr_record l) = lh_wr_run e l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; LH_RECORD_RUN; LH_WR_OUTPUT; LH_WR_RUN]);;

let LH_WR_ISSUED = prove
 (`!a x. MEM x (lh_concat_map I (SND (SND (lh_wr_record a)))) <=>
    ?s c n t. MEM s (SND (SND a)) /\ MEM (lh_sig c n t) (FST (SND a)) /\
              x = lh_checked c (list_of_seq s n)`,
  REWRITE_TAC[LH_WR_RECORD; SND; LH_FLAT_MAP] THEN
  REWRITE_TAC[LH_MEM_FLAT; LH_GRANT_ITEM] THEN
  MESON_TAC[]);;

let LH_WR_VECTORS = prove
 (`!ss catalog cap e tx items.
    ALL (\s. lh_submitted_tx catalog e s cap tx (APPEND e items)) ss
    ==> lh_wr_event (\top. ALL
        (\gs. ?s. lh_payload catalog top e (lh_canonical_tx tx) items s gs)
        (MAP (\s. lh_grants s items) ss))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; MAP] THENL
   [REWRITE_TAC[LH_WR_EVENT]; REPEAT GEN_TAC THEN STRIP_TAC] THEN
  MATCH_MP_TAC LH_WR_BOTH THEN ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_WR_TRANSACTION_BOUND) THEN
  REWRITE_TAC[LH_WR_EVENT; LH_PAYLOAD] THEN MESON_TAC[]);;

let LH_SOURCE_GRANTS = prove
 (`!a catalog cap e. lh_wr_step catalog cap e a ==>
    lh_wr_event (\top. lh_step_check catalog top e (lh_wr_record a)) /\
    lh_record_out e (lh_wr_record a) = APPEND e (lh_wr_items a) /\
    (!x. MEM x (lh_concat_map I (SND (SND (lh_wr_record a)))) <=>
       ?s c n t. MEM s (SND (SND a)) /\ MEM (lh_sig c n t) (FST (SND a)) /\
                 x = lh_checked c (list_of_seq s n))`,
  REWRITE_TAC[LH_WR_OUTPUT; LH_WR_ISSUED; LH_WR_STEP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_WR_RECORD; LH_STEP_CHECK; FST; SND; MAP_EQ_NIL] THEN
  FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP LH_WR_VECTORS));;

let LH_WR_PROGRAM = prove
 (`!l catalog cap e. lh_wr_history catalog cap e l ==>
      lh_wr_event (\top. lh_program catalog top e (MAP lh_wr_record l))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WR_HISTORY; MAP; LH_PROGRAM; LH_WR_OUTPUT] THENL
   [REWRITE_TAC[LH_WR_EVENT]; REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC LH_WR_BOTH THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LH_SOURCE_GRANTS) THEN SIMP_TAC[]]);;

let LH_WR_SPLIT = prove
 (`!xs ys catalog cap e. lh_wr_history catalog cap e (APPEND xs ys) <=>
    lh_wr_history catalog cap e xs /\ lh_wr_history catalog cap (lh_wr_run e xs) ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; LH_WR_HISTORY; LH_WR_RUN; CONJ_ASSOC]);;

let LH_SOURCE_COVERAGE = prove
 (`!l catalog cap e. lh_wr_history catalog cap e l ==>
    (?b. cap <= b /\ !top. b <= top ==> lh_program catalog top e (MAP lh_wr_record l)) /\
    (!xs ys. l = APPEND xs ys ==>
       lh_record_run e (MAP lh_wr_record xs) = lh_wr_run e xs /\
       lh_wr_history catalog cap e xs /\ lh_wr_history catalog cap (lh_wr_run e xs) ys)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_WR_PROGRAM) THEN REWRITE_TAC[LH_WR_EVENT] THEN
    STRIP_TAC THEN EXISTS_TAC `MAX cap b` THEN CONJ_TAC THENL
     [ARITH_TAC; GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    REWRITE_TAC[LH_WR_PREFIX] THEN ASM_MESON_TAC[LH_WR_SPLIT]]);;

let LH_WR_RAW = prove
 (`!tx k:num->A->bool w raw items. lh_raw_test k w raw items (lh_canonical_tx tx) <=>
                                     lh_raw_test k w raw items tx`,
  MATCH_MP_TAC LH_TX_INDUCT THEN
  REWRITE_TAC[LH_RAW_TEST; LH_EXEC_TX; distinctness "lh_tx"]);;

let LH_WR_POST = prove
 (`!a k:num->A->bool w raw.
    lh_raw_test k w raw (lh_contribution (lh_wr_record a)) (FST (lh_wr_record a)) <=>
    lh_raw_test k w raw (lh_wr_items a) (FST a)`,
  REWRITE_TAC[LH_WR_OUTPUT] THEN REWRITE_TAC[LH_WR_RECORD; FST; LH_WR_RAW]);;
