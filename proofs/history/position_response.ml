let LH_POSITION_OPEN = prove
 (`!k:num->A->bool w r N J G d h base P g b args args' xs xs' s n vs peers z.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    let t = lh_row_body (lh_formals n) vs peers z in
    lh_shifted base b d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_scope (LENGTH args + LENGTH xs) t /\
    ALL2 (lh_painted P g b) args args' /\ ALL2 (lh_painted P g b) xs xs'
    ==> lh_painted P g b (lh_open_many (APPEND args xs) (lh_inst s t))
                         (lh_open_many (APPEND args' xs') (lh_inst s t)) /\
        lh_row_notes k w r N J G (lh_row_values (lh_row_values (\i. lh_star k) (MAP E args)))
          (lh_row_values (\i. {}) (MAP R args')) (lh_inst s t)
          (MAP E xs) (lh_slot_vector (MAP R xs')) =
        R (lh_open_many (APPEND args' xs') (lh_inst s t))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_PAINT_OPEN THEN ASM_SIMP_TAC[LH_PAINT_APPEND; LH_INST; LH_MAP_LEVELS_SCOPE; LENGTH_APPEND];
    ALL_TAC] THEN
  SUBGOAL_THEN `MAP (lh_eval (k:num->A->bool) w r d) args = MAP (lh_eval k w r d) args' /\
                MAP (lh_eval k w r d) xs = MAP (lh_eval k w r d) xs'`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_PAINT_LIST_VALUE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`N:A->bool`;
    `J:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;`h:num->A lh_note->bool`;
    `\i:num. lh_star (k:num->A->bool)`;`args':lh_term list`;`s:num->lh_level`;`n:num`;
    `vs:lh_view list`;`peers:num list`;`z:num`;`MAP (lh_eval (k:num->A->bool) w r d) xs'`;
    `lh_vector_notes (lh_notes (k:num->A->bool) w r N J G d h) xs'`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_SLOT_PROGRAM)) THEN
  ANTS_TAC THENL [REWRITE_TAC[LENGTH_MAP] THEN ASM_MESON_TAC[LENGTH_MAP];
    ASM_REWRITE_TAC[LH_SLOT_MAP; LH_PEER_PROGRAM; LH_OPEN_ROW]]);;

let LH_POSITION_RESPONSE = prove
 (`!k:num->A->bool w r N J G d h base P g b n vs peers i z us ps ls js a view c xs a'
    args' js' major fields.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h and args = APPEND ps ls in
    let t = lh_inst (lh_actuals us) (lh_row_body (lh_formals n) vs peers z) in
    lh_shifted base b d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    (!j. lh_admissible N (d j) (h j)) /\
    lh_slot_responses k w r N J G E n vs peers i z us ps ls js a view c xs a' /\
    ALL2 (lh_painted P g b) args args' /\ ALL2 (lh_painted P g b) js js' /\
    lh_painted P g b a major /\ ALL2 (lh_painted P g b) xs fields /\
    lh_major_slots N J vs view c a a' (E a) (MAP E xs) (R major) (MAP R fields)
    ==> lh_painted P g b (lh_open_many (APPEND args xs) t) (lh_open_many (APPEND args' fields) t) /\
        lh_asks (MAP E (lh_recur_args ps ls js a)) (MAP R (APPEND args' (APPEND js' [major])))
          (G (lh_global (EL i peers) (MAP (lh_leval r) us))) =
        R (lh_open_many (APPEND args' fields) t)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_SLOT_RESPONSES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let k = `k:num->A->bool` and w = `w:lh_symbol->A list->A` and r = `r:num->num` and d = `d:num->A`
  and nf = `lh_notes (k:num->A->bool) w r N J G d h` in
  let obs = [k;w;r;`N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;d;
    `h:num->A lh_note->bool`;`base:num->A`;`P:lh_term->bool`;`g:num`;`b:num`] in
  MP_TAC(ISPECL (obs @ [`APPEND (ps:lh_term list) ls`;`args':lh_term list`;`xs:lh_term list`;
    `fields:lh_term list`;`lh_actuals us`;`n:num`;`vs:lh_view list`;`peers:num list`;`z:num`])
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_POSITION_OPEN)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC(LAND_CONV (REWRITE_CONV [MAP_APPEND; MAP]))] THEN
  let notes t = list_mk_comb(`MAP:(lh_term->A lh_note->bool)->lh_term list->(A lh_note->bool)list`,[nf;t]) in
  FIRST_ASSUM(MATCH_MP_TAC o SPECL [notes `args':lh_term list`;notes `js':lh_term list`;
    mk_comb(nf,`major:lh_term`);notes `fields:lh_term list`]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(MATCH_MP_TAC LH_PAINTED_SLOTS THEN
    MAP_EVERY EXISTS_TAC [`base:num->A`;`P:lh_term->bool`;`g:num`;`b:num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC(ISPECL [`a:lh_term`;`P:lh_term->bool`;`g:num`;`b:num`;`major:lh_term`;k;w;r;
    `base:num->A`;d] LH_PAINT_VALUE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[LH_NOTES_ADMISSIBLE]);;

let LH_ROW_CTOR_INSTRUCTION = prove
 (`!earlier bound n v vs peers rows i z j N:A->bool G ns.
    let old = lh_record_run [] earlier and f = lh_owner (EL i vs) and c = lh_row_ctor vs z in
    lh_program lh_catalog bound [] earlier /\ MEM (lh_group n v vs peers rows) old /\
    lh_row_at vs i z j /\ lh_builder_notes old N G
    ==> G (lh_global (lh_cname c) ns) = lh_ctor_instruction N (lh_cname c) f c G`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_listed (lh_record_run [] earlier) (lh_owner (EL i vs))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_REGISTERED_VIEW; LH_NOMINAL; LH_ROW_BOUNDS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`earlier:(lh_tx#lh_item list#(lh_item list)list)list`;`bound:num`;
    `n:num`;`v:lh_level`;`vs:lh_view list`;`peers:num list`;`rows:lh_term list`;`i:num`;
    `z:num`;`j:num`] LH_HISTORY_DIMENSIONS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`lh_owner (EL i vs)`;`EL j (lh_ctors (lh_owner (EL i vs)))`;
     `ns:num list`] o GEN_REWRITE_RULE I [LH_BUILDER_NOTES]) THEN
  ASM_SIMP_TAC[MEM_EL; LH_CTOR_INSTRUCTION]);;
