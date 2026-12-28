let LH_EXPANDED_FIELDS_CTX = prove
 (`!e m r cap wide ps h vs z.
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let c = EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide)) in
    lh_check_families e m r cap wide ps h /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ z IN lh_row_range vs
    ==> ?qs. lh_derives exp m r cap (lh_ctx (APPEND qs (lh_fields c)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`wide:lh_family list`;`vs:lh_view list`;`lh_row_index vs z`;
    `z:num`;`lh_row_tag vs z`] LH_WIDE_ROW) THEN
  ASM_SIMP_TAC[LH_ROW_RANGE_AT] THEN STRIP_TAC THEN
  ABBREV_TAC `f = EL (lh_row_index vs z) (wide:lh_family list)` THEN
  ABBREV_TAC `c = EL (lh_row_tag vs z) (lh_ctors f)` THEN
  SUBGOAL_THEN `MEM f (wide:lh_family list) /\ MEM c (lh_ctors f)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "f"; EXPAND_TAC "c"] THEN MATCH_MP_TAC MEM_EL THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_ctor_ok (APPEND e (lh_permit r (lh_headers m wide))) m r cap wide ps h f c`
    MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]) THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `c:lh_ctor` (cases "lh_ctor")) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN SUBST1_TAC) THEN
  REWRITE_TAC[LH_CTOR_OK; LET_DEF; LET_END_DEF; LH_FIELDS] THEN MESON_TAC[]);;

(* A fresh symbol may change the earlier temporary table off its
   vocabulary. Transport the original walk, then use the chosen trace. *)
let LH_RETURN_WALK = prove
 (`!k:num->A->bool e m r cap wide ps h vs z u w x fields p.
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let c = EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide)) in
    lh_check_families e m r cap wide ps h /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ z IN lh_row_range vs /\
    lh_prepared exp /\ lh_agrees (lh_vocab exp) u w /\
    lh_written_at k u r x wide vs p z fields
    ==> ?endd. lh_walk_fields k w r x (lh_fields c) fields endd`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_WRITTEN_AT; LH_WRITTEN_CASE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_EXPANDED_FIELDS_CTX)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `qs:lh_entry list`) THEN
  EXISTS_TAC `u':num->A` THEN MATCH_MP_TAC LH_WALK_AGREE THEN
  MAP_EVERY EXISTS_TAC [`u:lh_symbol->A list->A`;
    `APPEND e (lh_permit r (lh_headers m wide))`;`m:num`;`cap:num`;`qs:lh_entry list`] THEN
  ASM_REWRITE_TAC[]);;

let LH_INSTALLED_RETURN = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out u x fields y
       xs witness l p.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let z = lh_row_number k witness in
    let c = EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let cs = lh_row_range vs and owner = lh_row_index vs and ev = lh_eval k y r in
    let prev = lh_truth_rules k ev x cs rows owner result in
    let C = lh_written_at k u r x wide vs in
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_prepared e /\ lh_agrees (lh_vocab e) w y /\
    lh_prepared exp /\ lh_agrees (lh_vocab exp) u w /\
    lh_walk_fields k y r (\j. lh_star k) ps xs x /\
    lh_applicable prev witness /\ z IN cs /\ C p z fields /\
    lh_match_given k (rows z) (SND (lh_unpair k witness)) fields /\
    lh_field_tuple k (rows z) fields = SND (lh_unpair k witness) /\
    0 < l /\ (!j. j IN cs ==> lh_layout k ev l x (rows j)) /\
    lh_predicate_presentation k ev x cs rows owner result (lh_generated prev) C
    ==> lh_return_row k w e m r cap wide ps x (lh_fields c) fields y cs rows owner result witness`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_BLOCK_CONTEXT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_WIDE_ORDER) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `exp = APPEND e (lh_permit r (lh_headers m wide))` THEN
  ABBREV_TAC `z = lh_row_number (k:num->A->bool) witness` THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CHOSEN_TRACE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `pick = lh_pick_row e exp m r cap wide ps h vs` THEN
  REWRITE_TAC[LH_RETURN_ROW; LET_DEF; LET_END_DEF;
    ASSUME `lh_row_number (k:num->A->bool) witness = z`;
    ASSUME `APPEND e (lh_permit r (lh_headers m wide)) = exp`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[LH_CHECK_FAMILIES];
    MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;
      `w:lh_symbol->A list->A`;`m:num`;`r:num->num`;`cap:num`;`ps:lh_entry list`;
      `xs:A list`;`x:num->A`] LH_PARAMS_AGREE) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_AGREES];
    MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RETURN_WALK)) THEN
    SUBST1_TAC (ASSUME `APPEND e (lh_permit r (lh_headers m wide)) = exp`) THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`h:lh_level`;`lh_row_index vs z`;`lh_results (lh_row_ctor vs z)`;
        `lh_row_shapes vs z`;`SND (lh_at_row vs pick z)`] THEN
    ASM_REWRITE_TAC[o_THM];
    EXISTS_TAC `l:num` THEN ASM_SIMP_TAC[];
    FIRST_ASSUM(MP_TAC o SPEC `z:num` o GEN_REWRITE_RULE I [LH_PREDICATE_PRESENTATION]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`p:num#A list`;`fields:A list`] o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
