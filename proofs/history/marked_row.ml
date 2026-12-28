let LH_SELECTED_ROW = prove
 (`!k:num->A->bool w v e exp m r cap fs ps h own js zs ss slots rs d shape ys endd
     N J G label n z i ds ts.
    oc_sizes k /\ lh_agrees (lh_vocab e) w v /\ lh_known e r (lh_derives e m r cap) /\
    lh_realization k v exp m r cap /\ lh_selected_scope k v exp m r cap fs ps N J G label i /\
    lh_binders ps /\ lh_fits k v r ps d /\ lh_walk_fields k v r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
       fs ps h ps ps I own js zs ss slots rs /\
    lh_match_given k slots shape ys /\ lh_branch_at k d slots shape n z i ds ts
    ==> n < LENGTH zs /\ ?f l. EL n zs = lh_assume f /\
         lh_exposure k v r N J G (lh_before_field d ys n) (\j. {}) f
             (lh_input_route k (lh_eval k w r) z ds ts (label i)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`zs:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`lh_derives e m r cap`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`ps:lh_entry list`;
    `ps:lh_entry list`;`I:num->num`;`own:num`;`js:lh_term list`;`ss:lh_shape list`;
    `slots:lh_slot list`;`rs:lh_term list`;`d:num->A`;`ys:A list`;`endd:num->A`;
    `shape:A`;`n:num`;`z:num->A`;`i:num`;`ds:lh_term list`;`ts:lh_term list`] LH_BRANCH_TRACE) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun known -> FIRST_ASSUM(fun trace ->
    STRIP_ASSUME_TAC(MATCH_MP LH_INPUT_READS (CONJ known trace)))) THEN
  MP_TAC(ISPECL [`ds:lh_term list`;`ts:lh_term list`;`lh_vocab e`;`r:num->num`;
    `k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`] LH_ROUTE_AGREEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`f:lh_term`;`LENGTH (bs:lh_entry list)`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LH_SELECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [`exp:lh_item list`;`m:num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`lh_derives e m r cap`;`h:lh_level`;`g':lh_entry list`;
    `c':lh_entry list`;`is:lh_term list`] THEN ASM_REWRITE_TAC[]);;

let LH_MARKED_ROW = prove
 (`!k:num->A->bool w v e exp m r cap fs ps h own js zs ss slots rs d shape ys endd
     N J G label n z i ds ts.
    oc_sizes k /\ lh_agrees (lh_vocab e) w v /\ lh_known e r (lh_derives e m r cap) /\
    lh_realization k v exp m r cap /\ lh_marked_scope k v exp m r cap fs ps N J G label /\
    lh_binders ps /\ lh_fits k v r ps d /\ lh_walk_fields k v r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
       fs ps h ps ps I own js zs ss slots rs /\
    lh_match_given k slots shape ys /\ lh_branch_at k d slots shape n z i ds ts
    ==> n < LENGTH zs /\ ?f l. EL n zs = lh_assume f /\
         lh_exposure k v r N J G (lh_before_field d ys n) (\j. {}) f
             (lh_input_route k (lh_eval k w r) z ds ts (label i)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL LH_SELECTED_ROW) THEN
  ASM_SIMP_TAC[LH_ALL_SELECTED]);;
