(* A public tag is the constructor name. lh_row_tag is instead its
   ordinal in one component. Repeated copies can share a public tag. *)
let LH_TAGS_FRESH = prove
 (`!fs f e. lh_fresh e (lh_names fs) /\ MEM f fs ==>
    PAIRWISE (\x y. ~(x = y)) (MAP lh_cname (lh_ctors f))`,
  REWRITE_TAC[LH_FRESH; LH_NAMES; PAIRWISE_APPEND; LH_CONCAT_MAP] THEN
  SUBGOAL_THEN `!fs f. PAIRWISE (\x y. ~(x = y))
       (ITLIST (\a ys. APPEND (MAP lh_cname (lh_ctors a)) ys) fs []) /\
       MEM f fs ==> PAIRWISE (\x y. ~(x = y)) (MAP lh_cname (lh_ctors f))` MP_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; ITLIST; PAIRWISE_APPEND] THEN
    ASM_MESON_TAC[]; MESON_TAC[]]);;

let LH_PROGRAM_TAGS = prove
 (`!l cap f. lh_program lh_catalog cap [] l /\ lh_listed (lh_record_run [] l) f ==>
    PAIRWISE (\x y. ~(x = y)) (MAP lh_cname (lh_ctors f))`,
  REWRITE_TAC[LH_LISTED] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_LOCATE_BLOCK) THEN
  REWRITE_TAC[MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_step_check lh_catalog cap (lh_record_run [] xs) a` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PROGRAM_APPEND; LH_PROGRAM]; ALL_TAC] THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_RECORD_BLOCK o CONJ th)) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP LH_INSTALL_SPLIT o
    MATCH_MP LH_BACKED_INSTALL o CONJ th)) THEN
  REWRITE_TAC[LH_CHECK_FAMILIES] THEN STRIP_TAC THEN ASM_MESON_TAC[LH_TAGS_FRESH]);;

let LH_COMPONENT_TAGS = prove
 (`!l cap n v vs peers rows i.
    lh_program lh_catalog cap [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ i < LENGTH vs ==>
    PAIRWISE (\x y. ~(x = y)) (MAP lh_cname (lh_ctors (lh_spec (EL i vs))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_register (lh_record_run [] l)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_PROGRAM_REGISTER THEN MAP_EVERY EXISTS_TAC [`lh_catalog`;`cap:num`] THEN
    ASM_REWRITE_TAC[LH_REGISTER; LH_LISTED; MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_nominal (lh_record_run [] l) (EL i vs)` MP_TAC THENL
   [ASM_MESON_TAC[LH_REGISTER; ALL_MEM; MEM_EL]; ALL_TAC] THEN
  REWRITE_TAC[LH_NOMINAL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[LH_PROGRAM_TAGS]);;

let LH_TAG_AT = new_definition
 `lh_tag_at vs i c z <=>
    (?j. lh_row_at vs i z j) /\ lh_cname (lh_row_ctor vs z) = c`;;

let LH_PUBLIC_TAG_AT = prove
 (`!vs i z j. lh_row_at vs i z j ==>
    j < LENGTH (MAP lh_cname (lh_ctors (lh_spec (EL i vs)))) /\
    EL j (MAP lh_cname (lh_ctors (lh_spec (EL i vs)))) = lh_cname (lh_row_ctor vs z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC (MATCH_MP LH_ROW_BOUNDS th) THEN
    STRIP_ASSUME_TAC (REWRITE_RULE[LH_ROW_AT] th)) THEN
  ASM_SIMP_TAC[LENGTH_MAP; EL_MAP; LH_ROW_CTOR; FST; SND]);;

let LH_TAG_UNIQUE = prove
 (`!vs i c z u.
    PAIRWISE (\x y. ~(x = y)) (MAP lh_cname (lh_ctors (lh_spec (EL i vs)))) /\
    lh_tag_at vs i c z /\ lh_tag_at vs i c u ==> z = u`,
  REWRITE_TAC[LH_TAG_AT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j:num = j'` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP LH_DISTINCT_EL) THEN
    ASM_MESON_TAC[LH_PUBLIC_TAG_AT];
    ASM_MESON_TAC[LH_ROW_UNIQUE]]);;

let LH_PERMITTED_TAG = new_definition
 `lh_permitted_tag vs i c <=> ?z. lh_tag_at vs i c z`;;

let LH_TAG_ROW = new_definition
 `lh_tag_row n vs peers i c =
    lh_row_body (lh_formals n) vs peers (@z. lh_tag_at vs i c z)`;;

let LH_HISTORY_TAG_ROW = prove
 (`!l cap n v vs peers rows i z j.
    lh_program lh_catalog cap [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ lh_row_at vs i z j
    ==> let c = lh_cname (lh_row_ctor vs z) in
        lh_permitted_tag vs i c /\
        lh_tag_row n vs peers i c = lh_row_body (lh_formals n) vs peers z`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PERMITTED_TAG; LH_TAG_ROW] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_tag_at vs i (lh_cname (lh_row_ctor vs z)) z` ASSUME_TAC THENL
   [REWRITE_TAC[LH_TAG_AT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; AP_TERM_TAC] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `u:num` THEN BETA_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC LH_TAG_UNIQUE THEN MAP_EVERY EXISTS_TAC
      [`vs:lh_view list`;`i:num`;`lh_cname (lh_row_ctor vs z)`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LH_COMPONENT_TAGS THEN MAP_EVERY EXISTS_TAC
      [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`cap:num`;`n:num`;
       `v:lh_level`;`peers:num list`;`rows:lh_term list`] THEN ASM_MESON_TAC[LH_ROW_BOUNDS];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let LH_ROW_ASSIGNMENT = prove
 (`!k:num->A->bool w r N J G d p us t xs s.
    lh_row_notes k w (lh_from_list (MAP (lh_leval r) us)) N J G d p t xs s =
    lh_row_notes k w r N J G d p (lh_inst (lh_actuals us) t) xs s`,
  REWRITE_TAC[LH_ROW_NOTES; LH_NOTES_INST; LH_RESOLVE_LEVELS]);;
