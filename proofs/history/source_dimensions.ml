(* Expansion changes the terms in constructor fields. It preserves
   the order of the public constructors and the length of each list. *)
let LH_SOURCE_VIEW = new_definition
 `lh_source_view a <=>
   lh_spec a = lh_owner a \/
   ?ps us qs. lh_spec a = lh_special ps us qs (lh_owner a)`;;

let LH_SOURCE_COPIES = prove
 (`!key ps vs. lh_copy_view ps key vs ==> ALL lh_source_view vs`,
  MATCH_MP_TAC LH_KEY5_INDUCT THEN REWRITE_TAC[LH_COPY_VIEW; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:lh_view` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP LH_PAIR_RIGHT o C CONJ (ASSUME `MEM (y:lh_view) vs`)) THEN
  REWRITE_TAC[LH_SOURCE_VIEW] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_OWNER; LH_SPEC] THEN MESON_TAC[]);;

let LH_SOURCE_VIEWS = prove
 (`!e m r cap fs ps h keys hits wide vs.
   lh_expansion e m r cap fs ps h keys hits wide vs ==> ALL lh_source_view vs`,
  REWRITE_TAC[LH_EXPANSION; LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[MEM_APPEND; LH_MEM_FLAT; I_THM] THEN
  X_GEN_TAC `v:lh_view` THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP LH_PAIR_RIGHT o C CONJ (ASSUME `MEM (v:lh_view) orig`)) THEN
    REWRITE_TAC[LH_ORIGINAL_VIEW; LH_SOURCE_VIEW] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_OWNER; LH_SPEC];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP LH_PAIR_RIGHT o C CONJ (ASSUME `MEM (x:lh_view list) copies`)) THEN
    MESON_TAC[REWRITE_RULE[GSYM ALL_MEM] LH_SOURCE_COPIES; ASSUME `MEM (v:lh_view) x`]]);;

let LH_SOURCE_DIMENSIONS = prove
 (`!a. lh_source_view a ==>
   LENGTH (lh_indices (lh_spec a)) = LENGTH (lh_indices (lh_owner a)) /\
   LENGTH (lh_ctors (lh_spec a)) = LENGTH (lh_ctors (lh_owner a)) /\
   !j. j < LENGTH (lh_ctors (lh_spec a)) ==>
     lh_cname (EL j (lh_ctors (lh_spec a))) = lh_cname (EL j (lh_ctors (lh_owner a))) /\
     LENGTH (lh_fields (EL j (lh_ctors (lh_spec a)))) =
       LENGTH (lh_fields (EL j (lh_ctors (lh_owner a))))`,
  GEN_TAC THEN REWRITE_TAC[LH_SOURCE_VIEW] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LH_SPECIAL; LH_INDICES; LH_CTORS; LENGTH_MAP; LH_TOPEN; LH_TINST;
    LH_TMAP; LH_TSUB_LENGTH] THEN
  SIMP_TAC[EL_MAP; LH_SPECIAL_CTOR; LET_DEF; LET_END_DEF; LH_FIELDS; LH_CNAME;
    LH_TOPEN; LH_TINST; LH_TMAP; LH_TSUB_LENGTH; LENGTH_MAP]);;

let LH_SOURCE_GROUP_TX = prove
 (`!tx e s cap items n v vs peers rows.
    lh_transaction lh_catalog e s cap tx (APPEND e items) /\
    MEM (lh_group n v vs peers rows) items ==> ALL lh_source_view vs`,
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; APPEND_LCANCEL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MESON_TAC[LH_BODY_ITEMS; MEM; distinctness "lh_item"];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_SOURCE_VIEWS o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[LH_INSTALL; LET_DEF; LET_END_DEF]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_INSTALL_SPLIT) THEN
    ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT; LH_SKELETON_ITEMS;
       distinctness "lh_item"] THEN
    DISCH_THEN(CHOOSE_THEN (MP_TAC o MATCH_MP LH_PUBLISH_SHAPE o CONJUNCT2)) THEN
    REWRITE_TAC[distinctness "lh_item"; injectivity "lh_item"] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LH_DESIGNATE; APPEND_LCANCEL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    STRIP_TAC THEN ASM_MESON_TAC[LH_ROLE_ITEMS; distinctness "lh_item"];
    MESON_TAC[LH_BODY_ITEMS; MEM; distinctness "lh_item"]]);;

let LH_SOURCE_GROUP_RUN = prove
 (`!l cap e n v vs peers rows.
    lh_program lh_catalog cap e l /\ MEM (lh_group n v vs peers rows) (lh_record_run e l)
    ==> MEM (lh_group n v vs peers rows) e \/ ALL lh_source_view vs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROGRAM; LH_RECORD_RUN] THENL [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> FIRST_ASSUM(fun p -> FIRST_ASSUM(MP_TAC o MATCH_MP th o CONJ p))) THEN
  REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_BACKS]) THEN
  ASM_MESON_TAC[LH_SOURCE_GROUP_TX; LH_RECORD_ITEMS; distinctness "lh_item"]);;

let LH_HISTORY_DIMENSIONS = prove
 (`!l cap n v vs peers rows i z j.
    lh_program lh_catalog cap [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ lh_row_at vs i z j
    ==> let a = EL i vs in
        let ts = lh_ctors (lh_owner a) in
        j < LENGTH ts /\
        LENGTH (lh_indices (lh_spec a)) = LENGTH (lh_indices (lh_owner a)) /\
        lh_cname (lh_row_ctor vs z) = lh_cname (EL j ts) /\
        LENGTH (lh_fields (lh_row_ctor vs z)) = LENGTH (lh_fields (EL j ts))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[MEM; GSYM ALL_MEM] o
    MATCH_MP LH_SOURCE_GROUP_RUN o CONJ th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ROW_BOUNDS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_ROW_AT]) THEN
  MP_TAC(SPEC `EL i (vs:lh_view list)` LH_SOURCE_DIMENSIONS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[MEM_EL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_ROW_CTOR] THEN ASM_MESON_TAC[]);;
