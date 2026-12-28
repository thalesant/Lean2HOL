let LH_WRITTEN_AT = new_definition
 `lh_written_at (k:num->A->bool) v r d wide vs q j ys <=>
    lh_written_case k v r d
       (lh_fields (EL (lh_row_tag vs j) (lh_ctors (EL (lh_row_index vs j) wide))))
       (lh_row_index vs j) (lh_results (lh_row_ctor vs j)) q ys`;;

let LH_WRITTEN_CASES = new_definition
 `lh_written_cases (k:num->A->bool) v r d wide vs b code t q <=>
    !z. z IN lh_el k (code q) <=>
        ?j ys. j IN lh_row_range vs /\ lh_written_at k v r d wide vs q j ys /\
           z = lh_node k (lh_tuple k
                 [b (FST q);lh_series k (\n. t n q);lh_nat k (lh_row_tag vs j)]) ys`;;

let LH_REPACK_ALL = prove
 (`!k:num->A->bool w v e exp m r cap wide ps h vs d code j.
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap wide ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m wide ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ j IN lh_row_range vs
    ==> let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
        let slots = FST (lh_at_row vs pick j) and ts = SND (lh_at_row vs pick j) in
        (!q ys. lh_written_at k v r d wide vs q j ys ==>
           lh_field_tuple k slots ys IN lh_choices k ev d slots /\
           lh_match_given k slots (lh_field_tuple k slots ys) ys /\
           q = lh_index_at ev (lh_extend_tuple k d (lh_field_tuple k slots ys)) (lh_row_index vs j) ts) /\
        (!x ys. x IN lh_choices k ev d slots ==>
          (lh_actual_fields k ev d slots 0 x (code o lh_port_target k ev d slots 0 x) ys <=>
           lh_match_given k slots x ys /\
           lh_written_at k v r d wide vs
              (lh_index_at ev (lh_extend_tuple k d x) (lh_row_index vs j) ts) j ys))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_WRITTEN_AT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_REPACK_ROW) THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`exp:lh_item list`;`m:num`;`cap:num`;
    `wide:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`lh_row_shapes vs j`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CHOSEN_TRACE) THEN
  ASM_REWRITE_TAC[]);;

let LH_WRITTEN_PRIOR = prove
 (`!k:num->A->bool w v e exp m r cap wide ps h vs d code b tab D C t.
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap wide ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m wide ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\
    lh_direct_ready k (lh_leval r h) ev d b tab (lh_row_range vs) rows /\
    (!q. D q /\ C q ==> lh_written_cases k v r d wide vs b code t q)
    ==> ?fields. lh_prior_rows k ev d b (lh_row_range vs) rows (lh_row_index vs)
                  result (lh_row_tag vs) D C code t fields`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_PRIOR_PRESENTATION THEN
  MAP_EVERY EXISTS_TAC [`lh_leval r h`;`tab:num->(lh_slot list)list`;
    `lh_written_at (k:num->A->bool) v r d wide vs`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[LH_WRITTEN_CASES]; ALL_TAC] THEN
  let at j = MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `v:lh_symbol->A list->A`;`e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;
    `cap:num`;`wide:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;
    `d:num->A`;`code:num#A list->A`;j] LH_REPACK_ALL) in
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [at `j:num` THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; o_THM] THEN ASM_MESON_TAC[];
    FIRST_ASSUM(fun ready -> FIRST_ASSUM(fun shape ->
      let sz,rest = CONJ_PAIR (GEN_REWRITE_RULE I [LH_DIRECT_READY] ready) in
      let pos,rest = CONJ_PAIR rest in
      let lay = CONJUNCT1(CONJUNCT2 rest) in
      STRIP_ASSUME_TAC(MATCH_MP LH_SHAPE_LAYOUT (end_itlist CONJ [sz;pos;lay;shape])))) THEN
    at `lh_row_number (k:num->A->bool) s` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_ROW_FIELDS; LH_SHAPE_TARGET; LH_SHAPE_INDEX; o_THM] THEN
    ASM_MESON_TAC[]]);;
