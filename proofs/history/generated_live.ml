let LH_GENERATED_LIVE = prove
 (`!k:num->A->bool y pub e exp m r cap ps h wide vs n l peers tys rows.
    lh_live k e y /\ lh_indexed e /\ lh_agrees (lh_vocab e) y pub /\
    lh_pack_ok e exp m r cap ps h wide vs (lh_peers n l peers tys rows) /\
    (!i. i < LENGTH vs ==>
       pub (lh_global (EL i peers) (list_of_seq r n)) [] IN
         lh_el k (lh_eval k y r (\j. lh_star k) (lh_peer_type ps vs l i)))
    ==> lh_live k (APPEND e (lh_permit r (lh_generated_sigs n ps vs l peers))) pub`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_PACK_ORDER) THEN
  MATCH_MP_TAC LH_SIGS_LIVE THEN EXISTS_TAC `y:lh_symbol->A list->A` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[LH_ONLY_SIGS; LH_GENERATED_MEMBER; LH_FRESH_ONE;
      injectivity "lh_item"] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
    SUBGOAL_THEN `MEM (EL i peers) (peers:num list)` ASSUME_TAC THENL
     [MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_PACK_OK]) THEN
      REWRITE_TAC[LH_FRESH] THEN ASM_MESON_TAC[]];
    REWRITE_TAC[LH_GENERATED_MEMBER; injectivity "lh_item"] THEN MESON_TAC[];
    ASM_MESON_TAC[LH_GENERATED_LAYER; LH_LIVE];
    REWRITE_TAC[LH_GENERATED_MEMBER; injectivity "lh_item"] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LH_SIGS_KEY THEN MAP_EVERY EXISTS_TAC
      [`y:lh_symbol->A list->A`;`e:lh_item list`;`cap:num`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_MESON_TAC[LH_LIVE; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_STORED_SIG]]);;

let LH_STORED_PEER_VALUE = prove
 (`!k:num->A->bool y pub e n r cap ps vs l i pair c.
    let a = lh_peer_type ps vs l i and b = lh_close (FST pair) (SND pair) in
    let key = lh_global c (list_of_seq r n) and start = \j. lh_star k in
    oc_sizes k /\ lh_live k e y /\ lh_agrees (lh_vocab e) y pub /\
    lh_stored_sig ps vs l r cap (lh_derives e n r cap) i pair /\
    pub key [] IN lh_el k (lh_eval k y r start a)
    ==> lh_eval k y r start a = lh_eval k y r start b /\
        (!s. lh_meets k pub s (lh_value_req c (list_of_seq r n) b))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_STORED_SIG] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) y r (\j. lh_star k) (lh_peer_type ps vs l i) =
    lh_eval k y r (\j. lh_star k) (lh_close (FST pair) (SND pair))` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_TYPE_EQ]) THEN
    ASM_MESON_TAC[LH_AT_VALUE; LH_RELATIVE; LH_LIVE; LH_FITS_EMPTY]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; GEN_TAC] THEN
  MATCH_MP_TAC LH_SIGS_KEY THEN MAP_EVERY EXISTS_TAC
    [`y:lh_symbol->A list->A`;`e:lh_item list`;`cap:num`] THEN ASM_MESON_TAC[LH_LIVE]);;
