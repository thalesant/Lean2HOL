let LH_HIDDEN_NAME = prove
 (`!e m fs ps ks hits wide q roots bundles i.
    lh_renaming e m fs ps ks hits wide q roots bundles /\ i < LENGTH wide /\ ~(i < LENGTH fs)
    ==> MEM (lh_name (EL i wide)) (MAP FST (lh_concat_map (lh_sibling_list q) ks))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_FRONT_NAMES o MATCH_MP LH_RENAMING_ORDER) THEN
  SUBGOAL_THEN `i < LENGTH (MAP lh_name wide)` MP_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_MAP]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM (ISPECL [`lh_name`;`i:num`;`wide:lh_family list`] EL_MAP)] THEN
  ASM_REWRITE_TAC[EL_APPEND; LENGTH_MAP; LENGTH_APPEND] THEN DISCH_TAC THEN
  MATCH_MP_TAC MEM_EL THEN REWRITE_TAC[LENGTH_MAP] THEN ASM_ARITH_TAC);;

let LH_PUBLIC_NOTES = new_definition
 `lh_public_notes e (P:lh_symbol->A lh_note->bool) <=>
    (!z. lh_pure (P z)) /\
    (!c fs ns. lh_older e c fs ==> P (lh_global c ns) = {})`;;

let LH_PUBLIC_RESTRICT = prove
 (`!e old P:lh_symbol->A lh_note->bool.
    lh_public_notes e P /\ lh_includes old e ==> lh_public_notes old P`,
  REWRITE_TAC[LH_PUBLIC_NOTES; LH_INCLUDES; LH_OLDER] THEN MESON_TAC[]);;

let LH_OVERLAY_OLDER = prove
 (`!P:lh_symbol->A lh_note->bool wide c ns note e.
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_prepared e /\ lh_indexed e /\ lh_fresh e (lh_names wide) /\ ~lh_named e c /\ lh_public_notes e P
    ==> !f fs ms. lh_older e f fs ==> G (lh_global f ms) = {}`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OVERLAY_PUBLIC)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_named e f` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_OLDER; LH_INDEXED; LH_NAMES; MEM_APPEND];
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[LH_PUBLIC_NOTES]]);;

let LH_OVERLAY_MATCH = prove
 (`!P:lh_symbol->A lh_note->bool old n r0 gs wide0 g note0 e wide i ns note.
    let exp = APPEND old (lh_permit r0 (lh_headers n wide0)) in
    let G = lh_overlay P wide0 (lh_global g []) note0 in
    let H = lh_overlay P wide (lh_global (lh_name (EL i wide)) ns) note in
    lh_prepared old /\ lh_prepared e /\ lh_indexed e /\
    lh_fresh old (lh_names wide0) /\ lh_fresh e (lh_names wide) /\
    (!c. MEM c (MAP lh_name gs) ==> MEM c (MAP lh_name wide0)) /\
    lh_includes old e /\ (?nr. MEM (lh_block n gs nr) e) /\
    ~lh_named exp g /\ i < LENGTH wide /\ lh_public_notes e P
    ==> !z. z IN lh_vocab (APPEND old (lh_permit r0 (lh_headers n gs))) ==> G z = H z`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~lh_named old g /\ ~lh_named e (lh_name (EL i wide))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[LH_NAMED; MEM_APPEND];
      ASM_MESON_TAC[LH_FRESH_ONE; LH_NAMED; LH_FRESH_HEADER_AT]]; ALL_TAC] THEN
  let public xs = MP_TAC(ISPECL (`P:lh_symbol->A lh_note->bool`::xs)
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OVERLAY_PUBLIC)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  public [`wide0:lh_family list`;`g:num`;`[]:num list`;`note0:A lh_note->bool`;`old:lh_item list`] THEN
  public [`wide:lh_family list`;`lh_name (EL i wide)`;`ns:num list`;`note:A lh_note->bool`;`e:lh_item list`] THEN
  GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `f:lh_family` STRIP_ASSUME_TAC) o MATCH_MP LH_HEADER_VOCAB) THENL
   [FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o MATCH_MP LH_VOCAB_INCLUDES) THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (lh_name f) (MAP lh_name gs)` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_named e (lh_name f)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_INDEXED; LH_NAMES; MEM_APPEND]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`P:lh_symbol->A lh_note->bool`;`old:lh_item list`;`n:num`;`r0:num->num`;
    `wide0:lh_family list`;`g:num`;`note0:A lh_note->bool`] LH_OVERLAY_EARLIER) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[LH_PUBLIC_NOTES; LH_OLDER]);;
