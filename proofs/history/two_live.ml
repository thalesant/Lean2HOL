(* Discharge the actual extension contract, including uses in any
   agreeing table and at any caller valuation and validation ceiling. *)
let LH_TWO_EXTENSION = prove
 (`!k:num->A->bool raw s. oc_sizes k ==>
    lh_extension_data k [] (lh_initial k) (lh_permit s lh_two_out) (lh_two_table k raw s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_EXTENSION_DATA] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LH_AGREES; LH_VOCAB; IN_ELIM_THM; MEM; LH_PRESENT; LH_NAT_ROLES; ALL];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_TWO_EXPORTS];
    REPEAT GEN_TAC THEN REWRITE_TAC[LH_TWO_PRIMITIVES] THEN GEN_TAC THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP LH_TWO_AGREE) THEN
    let rules = map (ISPECL [`k:num->A->bool`;`lh_two_root (k:num->A->bool) s`])
      [LH_TWO_CASES; LH_TWO_BUILDS; LH_TWO_INSTALLED_PEERS] in
    ASM_SIMP_TAC (LH_TWO_ROOT_FIBRES::rules)]);;

let LH_TWO_RAW_TEST = prove
 (`!k:num->A->bool raw s.
    lh_raw_test k (lh_initial k) raw (lh_contribution (lh_two_record s))
      (FST (lh_two_record s))`,
  REWRITE_TAC[LH_RAW_TEST; LH_TWO_RECORD; LH_TWO_TX; FST; distinctness "lh_tx"]);;

let LH_TWO_LIVE = prove
 (`!k:num->A->bool raw s. oc_sizes k ==>
    lh_prefix_ready k raw (lh_with_roots k (lh_two_next k)) 3 [lh_two_record s] /\
    lh_live k (lh_permit s lh_two_out) (lh_two_table k raw s) /\
    lh_indexed (lh_permit s lh_two_out)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `lh_with_roots (k:num->A->bool) (lh_two_next k)`;`[]:lh_item list`;
    `lh_initial (k:num->A->bool)`;`lh_two_record s`;`lh_catalog`;`3`] LH_MIXED_STEP) THEN
  ASM_SIMP_TAC[LH_TWO_CHECK; LH_LIVE_EMPTY; LH_TWO_RAW_TEST; LH_PREFIX_READY;
    LH_AX; LH_PROGRAM; LH_REMAINING; GSYM LH_TWO_TABLE; LH_TWO_EXTENSION] THEN
  REWRITE_TAC[LH_INDEXED; MEM] THEN MESON_TAC[]);;

let LH_TWO_SOUND = prove
 (`!k:num->A->bool raw s. oc_sizes k ==>
    !m r b g x y t. lh_derives (lh_permit s lh_two_out) m r b (lh_eq g x y t)
    ==> lh_holds k (lh_two_table k raw s) r g x y t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `lh_with_roots (k:num->A->bool) (lh_two_next k)`;`lh_catalog`;`3`;
    `[lh_two_record s]`] LH_MIXED_SOUND) THEN
  ASM_SIMP_TAC[LH_TWO_CHECK; LH_TWO_RAW_TEST; LH_AX; LH_PROGRAM; LH_REMAINING;
    GSYM LH_TWO_TABLE; LH_TWO_EXTENSION; LET_DEF; LET_END_DEF; LH_RECORD_RUN; LH_BUILD]);;
