let LH_JOINT_OVERLAYS = prove
 (`!k:num->A->bool z u x r d old n r0 c gs ks0 hits0 wide0 q0 roots0 bundles0
     e m cap fs ks hits wide q roots bundles B i g N J P label.
    let pars = lh_pars (HD gs) and ps = lh_pars (HD fs) in
    let exp0 = APPEND old (lh_permit r0 (lh_headers n wide0)) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let key = lh_global (lh_name (EL i wide)) (list_of_seq r m) in
    let count = LENGTH (lh_indices (EL i wide)) in
    let G = lh_overlay P wide0 (lh_global g [])
              (lh_marker k N (label i) [] (z (lh_global g []) []) count) in
    let H = lh_overlay P wide key (lh_header_mark k N (label i) (u key []) count (LENGTH ps)) in
    lh_prepared old /\ lh_indexed old /\ lh_prepared e /\ lh_indexed e /\
    lh_fresh old (lh_names wide0) /\ lh_fresh e (lh_names wide) /\
    lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_includes old e /\ (?nr. MEM (lh_block n gs nr) e) /\
    ~lh_named exp0 g /\ z (lh_global g []) [] = lh_eval k u r d B /\
    i < LENGTH wide /\ ~(i < LENGTH fs) /\ lh_public_notes e P /\
    lh_earlier_observer k z old n r0 c N J G wide0 pars x g /\
    lh_selected_scope k u exp m r cap wide ps N J H label i
    ==> lh_joint_watch k z u x r d old n r0 c gs wide0 e m cap fs ks wide q B i g N J G J H label`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~lh_named old g /\ ~lh_named e (lh_name (EL i wide))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[LH_NAMED; MEM_APPEND];
      ASM_MESON_TAC[LH_FRESH_ONE; LH_NAMED; LH_FRESH_HEADER_AT]]; ALL_TAC] THEN
  REWRITE_TAC[LH_JOINT_WATCH; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `note0 = lh_marker (k:num->A->bool) N (label i) [] ((z:lh_symbol->A list->A) (lh_global g []) [])
              (LENGTH (lh_indices (EL i wide)))` THEN
  ABBREV_TAC `note = lh_header_mark (k:num->A->bool) N (label i)
    ((u:lh_symbol->A list->A) (lh_global (lh_name (EL i wide)) (list_of_seq r m)) [])
    (LENGTH (lh_indices (EL i wide))) (LENGTH (lh_pars (HD fs)))` THEN
  let p = `P:lh_symbol->A lh_note->bool` in
  let pre = [p;`wide0:lh_family list`;`g:num`;`[]:num list`;`note0:A lh_note->bool`] in
  let post = [p;`wide:lh_family list`;`lh_name (EL i wide)`;`list_of_seq (r:num->num) m`;
              `note:A lh_note->bool`] in
  let use xs th = MP_TAC(ISPECL xs (REWRITE_RULE[LET_DEF; LET_END_DEF] th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PUBLIC_NOTES]) THEN
  use [`e:lh_item list`;`old:lh_item list`;p] LH_PUBLIC_RESTRICT THEN
  use (pre @ [`old:lh_item list`]) LH_OVERLAY_OLDER THEN
  use (post @ [`e:lh_item list`]) LH_OVERLAY_OLDER THEN
  use post LH_OVERLAY_PURE THEN
  use [p;`e:lh_item list`;`wide:lh_family list`;`i:num`;`list_of_seq (r:num->num) m`;
       `note:A lh_note->bool`] LH_OVERLAY_LATER THEN
  use [`e:lh_item list`;`m:num`;`fs:lh_family list`;`lh_pars (HD fs)`;`ks:lh_instance list`;
       `hits:lh_hit list`;`wide:lh_family list`;`q:lh_instance->num->num`;`roots:lh_family list`;
       `bundles:(lh_family list)list`;`i:num`] LH_HIDDEN_NAME THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY(REFL_TAC) THENL
   [REWRITE_TAC[LH_OVERLAY];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OVERLAY_MATCH) THEN
    EXISTS_TAC `e:lh_item list` THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP LH_FRONT_NAMES o MATCH_MP LH_RENAMING_ORDER o
        check (fun th -> aconv (hd(snd(strip_comb(concl th)))) `old:lh_item list`)) THEN
      DISCH_THEN SUBST1_TAC THEN SIMP_TAC[MEM_APPEND];
      ASM_MESON_TAC[]];
    REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
