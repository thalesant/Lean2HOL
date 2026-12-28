(* The recurrence is stated on the written constructors, before compaction. *)
let LH_WRITTEN_STEPS = new_definition
 `lh_written_steps (k:num->A->bool) v r d wide h b t q <=>
    t 0 q = lh_seed k h b q /\
    !n. t (SUC n) q = lh_tuple k
       [lh_seed k h b q;
        lh_tuple k (MAP (\c. lh_written_view k v r d n (lh_fields c))
                        (lh_ctors (EL (FST q) wide)))]`;;

let LH_WRITTEN_TABLE = prove
 (`!k:num->A->bool w v e exp m r cap fs ps h vs d code i.
    oc_sizes k /\ lh_agrees (lh_vocab e) w v /\ lh_known e r (lh_derives e m r cap) /\
    lh_realization k w e m r cap /\ lh_realization k v e m r cap /\
    lh_realization k v exp m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k w r ps d /\ lh_fits k v r ps d /\ lh_completes k v r m fs ps d code /\
    lh_positive e exp m r cap fs ps h vs /\ i < LENGTH fs
    ==> let pick = lh_pick_row e exp m r cap fs ps h vs in
        let tab = lh_ordered_table fs (\i j. FST (pick i j)) in
        ALL (lh_first_legal k (lh_eval k w r) d (lh_index_domain k w r d fs)) (tab i) /\
        (!n. MAP (lh_seen k (lh_eval k w r) d code n) (tab i) =
             MAP (\c. lh_written_view k v r d n (lh_fields c)) (lh_ctors (EL i fs)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `pick = lh_pick_row e exp m r cap fs ps h vs` THEN
  SUBGOAL_THEN `!j. j < LENGTH (lh_ctors (EL i fs)) ==>
    lh_first_legal (k:num->A->bool) (lh_eval k w r) d (lh_index_domain k w r d fs)
      (FST ((pick:num->num->lh_slot list#lh_term list) i j)) /\
    (!n. lh_seen k (lh_eval k w r) d code n (FST (pick i j)) =
         lh_written_view k v r d n (lh_fields (EL j (lh_ctors (EL i fs)))))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC(SPECL [`e:lh_item list`;`exp:lh_item list`;`m:num`;
      `r:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;
      `vs:lh_view list`;`i:num`;`j:num`] LH_PICK_TRACE) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
    ASM_MESON_TAC[LH_FIRST_FIELD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_ORDERED_TABLE; GSYM ALL_EL; LENGTH_LIST_OF_SEQ] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[EL_LIST_OF_SEQ];
    GEN_TAC THEN GEN_REWRITE_TAC I [LIST_EQ] THEN
    REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
    ASM_SIMP_TAC[EL_MAP; EL_LIST_OF_SEQ; LENGTH_LIST_OF_SEQ]]);;
