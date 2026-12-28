let LH_COMPARISON_WATCHES = new_definition
 `lh_comparison_watches (k:num->A->bool) u0 u x r d old n r0 c gs wide0 e m cap fs wide B i <=>
    let pars = lh_pars (HD gs) and ps = lh_pars (HD fs) in
    let exp0 = APPEND old (lh_permit r0 (lh_headers n wide0)) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let key = lh_global (lh_name (EL i wide)) (list_of_seq r m) in
    let count = LENGTH (lh_indices (EL i wide)) in
    let g = lh_spare exp0 in
    let z = lh_ghost_value u0 g (lh_eval k u r d B) in
    ?P N J label.
    let G = lh_overlay P wide0 (lh_global g [])
              (lh_marker k N (label i) [] (z (lh_global g []) []) count) in
    let H = lh_overlay P wide key (lh_header_mark k N (label i) (u key []) count (LENGTH ps)) in
    lh_public_notes e P /\
    lh_earlier_observer k z old n r0 c N J G wide0 pars x g /\
    lh_selected_scope k u exp m r cap wide ps N J H label i`;;

let LH_COMPARISON_PAIR = prove
 (`!k:num->A->bool u0 u x r d old n r0 c gs ks0 hits0 wide0 q0 roots0 bundles0
     e m cap fs ks hits wide q roots bundles B i.
    let pars = lh_pars (HD gs) and ps = lh_pars (HD fs) in
    let exp0 = APPEND old (lh_permit r0 (lh_headers n wide0)) in
    lh_prepared old /\ lh_indexed old /\ lh_prepared e /\ lh_indexed e /\
    lh_fresh old (lh_names wide0) /\ lh_fresh e (lh_names wide) /\
    lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_includes old e /\ (?nr. MEM (lh_block n gs nr) e) /\
    lh_prepared exp0 /\ i < LENGTH wide /\ ~(i < LENGTH fs) /\
    lh_comparison_watches k u0 u x r d old n r0 c gs wide0 e m cap fs wide B i
    ==> ?z g N J G K H label.
         lh_agrees (lh_vocab exp0) u0 z /\
         lh_joint_watch k z u x r d old n r0 c gs wide0 e m cap fs ks wide q B i g N J G K H label`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_COMPARISON_WATCHES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let exp0 = `APPEND old (lh_permit r0 (lh_headers n wide0))` in
  MP_TAC(ISPECL [`u0:lh_symbol->A list->A`;exp0;`lh_eval (k:num->A->bool) u r d B`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_GHOST_EXTENSION)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  let g = mk_comb(`lh_spare`,exp0) in
  let z = list_mk_comb(`lh_ghost_value (u0:lh_symbol->A list->A)`,
    [g;`lh_eval (k:num->A->bool) u r d B`]) in
  MP_TAC(INST [z,`z:lh_symbol->A list->A`;g,`g:num`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_JOINT_OVERLAYS))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
    DISCH_THEN(fun th ->
      let args = snd(strip_comb(concl th)) in
      MAP_EVERY EXISTS_TAC (z::snd(chop_list 21 args)) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ACCEPT_TAC th])]);;
