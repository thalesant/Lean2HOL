let LH_PAIRED_START = prove
 (`!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names xs ys limit.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_program lh_catalog limit [] (APPEND xs ys) /\
    e = lh_record_run [] xs /\ now = lh_record_run [] (APPEND xs ys)
    ==> !t n d h u j.
        lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n t /\
        lh_scan_inputs k v r N K H x y s (SND p0) n d h u j
        ==> lh_decorated k w r0 N J G d h (lh_paired_terms e old p0 q0 now later p q hits s rho B g n t) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n t)`,
  let compare th pairs =
    MP_TAC(INST pairs (SPEC_ALL th)) THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[]] in
  let atom t =
    MP_TAC(INST [t,`t:lh_term`] (SPEC_ALL LH_WRITTEN_COMPARE)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[LH_PAIRED_TERMS; LH_PAINT_SCAN; LH_AFTER_SCAN; LH_SPECIAL_TERM; LH_INST;
      LH_MAP_LEVELS; LH_SUB; LH_SCANNED_TERM; LH_WALK_CONST] THEN
    REWRITE_TAC[LH_WALK; SND; LH_APPS] in
  let binder i =
    let con = SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SCAN_CONGRUENCE) in
    let part = DISCH_ALL (el i (CONJUNCTS (UNDISCH con))) in
    let rule = if i = 2 then part else
       INST [`a:lh_term`,`z:lh_term`;`a':lh_term`,`z':lh_term`] part in
    REWRITE_TAC[LH_PAIRED_TERMS; LH_PAINT_SCAN; LH_AFTER_SCAN; LH_SPECIAL_NODES; LH_SCAN_LAMBDA] THEN
    REWRITE_TAC[GSYM LH_PAIRED_TERMS; GSYM LH_AFTER_SCAN] THEN
    MATCH_MP_TAC (GEN_ALL rule) THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN TRY(MATCH_MP_TAC LH_SCAN_PUSH) THEN FIRST_ASSUM ACCEPT_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_TERM_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REPEAT (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT GEN_TAC) THEN
  TRY (FIRST (map (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th))
    (CONJUNCTS LH_VISIBLE_PARTS))) THENL
   [compare LH_COMPARE_VAR [`a:num`,`i:num`];
    atom `lh_sort_tm a`;
    atom `lh_const_tm a0 a1`;
    compare LH_COMPARE_NODE [`a0:lh_term`,`a:lh_term`;`a1:lh_term`,`z:lh_term`];
    binder 0; binder 1; binder 2;
    compare LH_COMPARE_PROJ [`a2:lh_term`,`t:lh_term`;`a0:num`,`f:num`;`a1:num`,`i:num`];
    atom `lh_numeral a`;
    atom `lh_string a`]);;

let LH_ITER_EMPTY = prove
 (`!n. ITER n (lh_push ({}:A->bool)) (\i. {}) = (\i. {})`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; LH_EMPTY_PUSH]);;

let LH_FIELD_START = prove
 (`!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names xs ys limit n t h fields.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_program lh_catalog limit [] (APPEND xs ys) /\
    e = lh_record_run [] xs /\ now = lh_record_run [] (APPEND xs ys) /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n t /\
    (!i. i < SND p0 ==> x i = lh_eval k v r y (s i) /\
        h i = lh_notes k v r N K H y (\j. {}) (s i))
    ==> lh_notes k w r0 N J G (lh_before_field x fields n) (ITER n (lh_push {}) h)
          (lh_paired_terms e old p0 q0 now later p q hits s rho B g n t) =
        lh_notes k v r N K H (lh_before_field y fields n) (\j. {})
          (lh_after_scan now later p q s rho n t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LH_PAIRED_START) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`t:lh_term`;`n:num`;`lh_before_field (x:num->A) fields n`;
    `ITER n (lh_push {}) (h:num->A lh_note->bool)`;`lh_before_field (y:num->A) fields n`;
    `\j:num. {}:A lh_note->bool`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`n:num`;`k:num->A->bool`;`v:lh_symbol->A list->A`;`r:num->num`;`N:A->bool`;
      `K:num->num`;`H:lh_symbol->A lh_note->bool`;`x:num->A`;`y:num->A`;`s:num->lh_term`;
      `SND (p0:lh_level list#num)`;`0`;`x:num->A`;`h:num->A lh_note->bool`;
      `y:num->A`;`\j:num. {}:A lh_note->bool`;`fields:A list`] LH_SCAN_FIELDS) THEN
    REWRITE_TAC[LH_ITER_EMPTY; ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC LH_SCAN_BASE THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[LH_DECORATED; PAIR_EQ] THEN MESON_TAC[]]);;
