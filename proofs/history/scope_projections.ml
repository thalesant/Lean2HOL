let LH_HEADER_STATIC = prove
 (`!old m r wide. lh_fresh old (lh_names wide)
    ==> lh_static old (APPEND old (lh_permit r (lh_headers m wide)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_ONLY_STATIC THEN
  MP_TAC(SPEC_ALL (INST [`old:lh_item list`,`e:lh_item list`;`wide:lh_family list`,`fs:lh_family list`]
    (SPEC_ALL LH_FRESH_HEADERS))) THEN ASM_REWRITE_TAC[LH_FRESH_BATCH; LH_ONLY_SIGS] THEN
  STRIP_TAC THEN GEN_TAC THEN REWRITE_TAC[LH_HEADERS; MEM_MAP] THEN
  STRIP_TAC THEN ASM_MESON_TAC[LH_HEADERS; MEM_MAP]);;

let LH_SCOPE_NODES = prove
 (`!k:num->A->bool y w old e m r cap.
    lh_prepared old /\ lh_indexed old /\ lh_static old e /\
    lh_ctor_data k y old /\ lh_agrees (lh_vocab old) y w
    ==> lh_installed_nodes k w old e m r cap`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_TRANSPORT_NODES THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_KEPT_NODES THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`old:lh_item list`,`e:lh_item list`;`old:lh_item list`,`out:lh_item list`;
    `w:lh_symbol->A list->A`,`z:lh_symbol->A list->A`] (SPEC_ALL LH_EARLIER_CTOR)) THEN
  ASM_REWRITE_TAC[LH_SAME_KEYS; SUBSET_REFL] THEN ASM_MESON_TAC[]);;

let LH_SCOPE_PROJECTIONS = prove
 (`!k:num->A->bool raw next limit l y w old m r cap wide P c ns note.
    let public = lh_record_run [] l and handler = lh_with_roots k next in
    let N = lh_role_mask k (lh_prefix_table k raw handler l) public in
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_prefix_ready k raw handler limit l /\ lh_includes old public /\
    lh_prepared old /\ lh_indexed old /\ lh_fresh old (lh_names wide) /\ ~lh_named old c /\
    lh_ctor_data k y old /\ lh_agrees (lh_vocab old) y w /\ lh_live k e w /\
    lh_builder_notes public N P
    ==> lh_projection_calls k w old e m r cap N (lh_projection_tag public) G`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_PROJECTION_CALLS) THEN
  EXISTS_TAC `limit:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_LIVE]) THEN
  MP_TAC(SPEC_ALL LH_HEADER_STATIC) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC LH_SCOPE_NODES THEN EXISTS_TAC `y:lh_symbol->A list->A` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_BUILDER_OVERLAY) THEN
    EXISTS_TAC `lh_record_run [] l` THEN ASM_REWRITE_TAC[]]);;
