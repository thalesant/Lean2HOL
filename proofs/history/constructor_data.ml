(* Store projections for every field number. Both halves of this
   invariant survive a change of caller and extension by fresh keys. *)
let LH_CTOR_DATA = new_definition
 `lh_ctor_data (k:num->A->bool) y e <=>
    !f. lh_listed e f ==>
        (!j. j < LENGTH (lh_ctors f) ==> lh_keeps_ctor k y e f j) /\
        (!i z. y (lh_projection (lh_name f) i) [z] = lh_select_field k i z)`;;

let LH_EARLIER_CTOR = prove
 (`!k:num->A->bool y z e out f.
    lh_prepared e /\ lh_indexed e /\ lh_same_keys e out /\
    lh_vocab e SUBSET lh_vocab out /\ lh_agrees (lh_vocab e) y z /\
    lh_ctor_data k y e /\ lh_listed e f
    ==> (!j. j < LENGTH (lh_ctors f) ==> lh_keeps_ctor k z out f j) /\
        (!i x. z (lh_projection (lh_name f) i) [x] = lh_select_field k i x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:lh_family` o GEN_REWRITE_RULE I [LH_CTOR_DATA]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_KEPT_LATER THEN
    MAP_EVERY EXISTS_TAC [`y:lh_symbol->A list->A`;`e:lh_item list`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER; LH_NAMED];
      ASM_MESON_TAC[LH_LISTED_CONSTRUCTOR]];
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `lh_projection (lh_name f) i IN lh_vocab e` ASSUME_TAC THENL
     [REWRITE_TAC[LH_VOCAB; IN_ELIM_THM] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_LISTED]) THEN
      DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN ASM_MESON_TAC[MEM_MAP];
      ASM_MESON_TAC[LH_AGREES]]]);;

let LH_CTOR_DATA_STEP = prove
 (`!k:num->A->bool y z e a limit.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    lh_agrees (lh_vocab e) y z /\ lh_ctor_data k y e /\
    (!m fs ks hits wide vs packs f.
       FST a = lh_inductives m fs ks hits wide vs packs /\ MEM f fs ==>
       (!j. j < LENGTH (lh_ctors f) ==> lh_keeps_ctor k z (lh_record_out e a) f j) /\
       (!i x. z (lh_projection (lh_name f) i) [x] = lh_select_field k i x))
    ==> lh_ctor_data k z (lh_record_out e a)`,
  REWRITE_TAC[LH_CTOR_DATA] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN REWRITE_TAC[LH_LISTED; LH_OUT_CONTRIBUTION; MEM_APPEND] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `fs:lh_family list`
    (X_CHOOSE_THEN `nr:num list` (CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC)))) THENL
   [MATCH_MP_TAC LH_EARLIER_CTOR THEN
    MAP_EVERY EXISTS_TAC [`y:lh_symbol->A list->A`;`e:lh_item list`] THEN
    ASM_REWRITE_TAC[LH_CTOR_DATA; LH_VOCAB_APPEND] THEN
    REWRITE_TAC[GSYM LH_OUT_CONTRIBUTION] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[LH_KEYS_STEP; LH_RECORD_STEP]; ASM_MESON_TAC[LH_LISTED]];
    MP_TAC(SPECL [`limit:num`;`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
      `n:num`;`fs:lh_family list`;`nr:num list`] LH_RECORD_BLOCK) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[GSYM LH_OUT_CONTRIBUTION] THEN
    ASM_MESON_TAC[]]);;

let LH_CTOR_USES = prove
 (`!k:num->A->bool y z e m r cap.
    lh_prepared e /\ lh_indexed e /\ lh_ctor_data k y e /\ lh_agrees (lh_vocab e) y z
    ==> lh_record_cases k z e m r cap /\ lh_projection_table k z e m r cap /\
        lh_builds k z e m r cap /\ lh_unique_single e m r cap /\
        lh_installed_nodes k z e e m r cap`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_ctor_data (k:num->A->bool) z e` ASSUME_TAC THENL
   [REWRITE_TAC[LH_CTOR_DATA] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC LH_EARLIER_CTOR THEN
    MAP_EVERY EXISTS_TAC [`y:lh_symbol->A list->A`;`e:lh_item list`] THEN
    ASM_REWRITE_TAC[SUBSET_REFL; LH_SAME_KEYS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~MEM lh_templates e /\
    (!f j. lh_listed e f /\ j < LENGTH (lh_ctors f) ==> lh_keeps_ctor (k:num->A->bool) z e f j)`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER; LH_CTOR_DATA]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_KEPT_CASES THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LH_PROJECTION_TABLE; LH_SINGLE] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_CTOR_DATA]) THEN
    REWRITE_TAC[LH_LISTED] THEN MESON_TAC[];
    MATCH_MP_TAC LH_KEPT_BUILDS THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[LH_REGISTER_LAWS; LH_PREPARED];
    MATCH_MP_TAC LH_KEPT_NODES THEN ASM_REWRITE_TAC[]]);;

let LH_BLOCK_CTOR_DATA = prove
 (`!k:num->A->bool raw next limit e w a m fs ks hits wide vs packs.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_step_check lh_catalog limit e a /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\
    (!f j ns. MEM f fs /\ j < LENGTH (lh_ctors f) /\
       MEM (lh_checked (lh_cname (EL j (lh_ctors f))) ns) (lh_record_out e a) ==>
      let b = lh_select_levels e a ns and cap = lh_select_cap e a in
      let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
      let v = lh_root_table k w e m b cap fs wide ps h vs in
      lh_owner_laws k w v m b ps h f)
    ==> let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
        lh_ctor_data k y (lh_record_out e a) /\ lh_agrees (lh_vocab e) w y`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE]) THEN
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
     `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_ADVANCE_CTOR_OLD THEN MAP_EVERY EXISTS_TAC tx THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
    FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
      STRIP_ASSUME_TAC(MATCH_MP LH_INSTALL_SPLIT (MATCH_MP LH_BACKED_INSTALL (CONJ p q))))) THEN
    ASM_MESON_TAC[LH_CHECK_FAMILIES];
    DISCH_TAC] THEN
  MATCH_MP_TAC LH_CTOR_DATA_STEP THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`limit:num`] THEN
  ASM_REWRITE_TAC[injectivity "lh_tx"] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT2 th) THEN
    MAP_EVERY (SUBST_ALL_TAC o SYM) (CONJUNCTS(CONJUNCT1 th))) THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PUBLISH_CTOR) THEN
    MAP_EVERY EXISTS_TAC (`limit:num`::tx) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN MATCH_MP_TAC LH_ADVANCE_FIELD THEN
    MAP_EVERY EXISTS_TAC tx THEN ASM_REWRITE_TAC[]]);;
