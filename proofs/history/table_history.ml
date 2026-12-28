(* Agreement is available before the new primitive laws have been proved. *)
let LH_TABLE_HISTORY = new_definition
 `lh_table_history (k:num->A->bool) raw handler limit l <=>
    lh_program lh_catalog limit [] l /\
    (!xs ys. l = APPEND xs ys ==>
      lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs)
        (lh_prefix_table k raw handler l))`;;

let LH_PREFIX_OF_SNOC = prove
 (`!l:A list a xs ys. APPEND l [a] = APPEND xs ys
    ==> xs = APPEND l [a] \/ ?zs. l = APPEND xs zs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `ys:A list = []` THENL
   [ASM_MESON_TAC[APPEND_NIL]; DISJ2_TAC THEN EXISTS_TAC `BUTLAST (ys:A list)`] THEN
  SUBGOAL_THEN `LAST (ys:A list) = a` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `LAST:A list->A` o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[LAST_APPEND; LAST;NOT_CONS_NIL] THEN MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `APPEND (xs:A list)` o MATCH_MP APPEND_BUTLAST_LAST) THEN
  ASM_REWRITE_TAC[APPEND_ASSOC] THEN ASM_MESON_TAC[APPEND_RCANCEL]);;

let LH_TABLE_HISTORY_STEP = prove
 (`!k:num->A->bool raw handler limit l t.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    lh_agrees (lh_vocab e) w (lh_advance k raw handler e w t)
    ==> lh_table_history k raw handler limit (APPEND l [t])`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_TABLE_HISTORY] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o el 1 o CONJUNCTS o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[LH_PROGRAM_APPEND;LH_PROGRAM]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_TAC `zs:(lh_tx#lh_item list#(lh_item list)list)list`) o MATCH_MP LH_PREFIX_OF_SNOC) THENL
   [REWRITE_TAC[LH_AGREES_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC LH_AGREES_TRANS THEN EXISTS_TAC `lh_prefix_table (k:num->A->bool) raw handler l` THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[LH_READY_PREFIX];
    SUBGOAL_THEN `lh_vocab (lh_record_run [] xs) SUBSET lh_vocab (lh_record_run [] l)`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[LH_PROGRAM_APPEND;LH_RUN_VOCAB]; ALL_TAC] THEN
    REWRITE_TAC[LH_PREFIX_TABLE;LH_FOLD_APPEND;LH_BUILD] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_PREFIX_TABLE]) THEN ASM_MESON_TAC[LH_AGREES;SUBSET]]);;

let LH_TABLE_HISTORY_AT = prove
 (`!k:num->A->bool raw handler limit l xs t ys.
    let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
    let out = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    lh_table_history k raw handler limit l /\ l = APPEND xs (CONS t ys)
    ==> lh_program lh_catalog limit [] xs /\ lh_stable_roles e out /\
        lh_agrees (lh_vocab e) w v /\
        lh_agrees (lh_vocab (lh_record_out e t)) (lh_advance k raw handler e w t) v`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_TABLE_HISTORY] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_PROGRAM_APPEND]; ASM_MESON_TAC[LH_PREFIX_ROLES];
    ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`APPEND xs [t:lh_tx#lh_item list#(lh_item list)list]`;
     `ys:(lh_tx#lh_item list#(lh_item list)list)list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
  REWRITE_TAC[LH_PREFIX_TABLE;LH_FOLD_APPEND;LH_PROGRAM_APPEND;LH_BUILD;LH_RECORD_RUN]);;

let LH_BUILTIN_ACCESS = prove
 (`!k:num->A->bool raw next limit l op c ns.
    let handler = lh_block_handler k next in
    let out = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    lh_table_history k raw handler limit l /\ ~lh_base_role op /\
    MEM (lh_roleof op c) out /\ (ns = [] \/ MEM (lh_checked c ns) out)
    ==> ?xs t ys n a b.
        let e = lh_record_run [] xs and w = lh_prefix_table k raw handler xs in
        l = APPEND xs (CONS t ys) /\ FST t = lh_builtin op c n a b /\
        lh_program lh_catalog limit [] xs /\ lh_prepared e /\ lh_indexed e /\
        lh_step_check lh_catalog limit e t /\ lh_prim_scheme e op n a /\
        lh_stable_roles e out /\ lh_agrees (lh_vocab e) w v /\
        v (lh_global c ns) [] = next e w t (lh_global c ns) []`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_TABLE_HISTORY]) THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
    `op:lh_role`;`c:num`] LH_BUILTIN_ORIGIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> STRIP_ASSUME_TAC(MATCH_MP
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TABLE_HISTORY_AT) (CONJ p q)))) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)(MATCH_MP
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_PAGES) (CONJ p q)))) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `ss:(num->num)list`) THEN
  SUBGOAL_THEN `lh_prepared (lh_record_run [] xs) /\ lh_indexed (lh_record_run [] xs) /\
    lh_same_keys (lh_record_out (lh_record_run [] xs) a) (lh_record_run [] l)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REQUEST_PREFIX]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `a:lh_tx#lh_item list#(lh_item list)list`;`ys:(lh_tx#lh_item list#(lh_item list)list)list`;
    `n:num`;`t:lh_term`;`b:lh_body`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  SUBGOAL_THEN `lh_global c ns IN lh_vocab (lh_record_out (lh_record_run [] xs) a)` ASSUME_TAC THENL
   [REWRITE_TAC[LH_VOCAB; IN_ELIM_THM] THEN
    ASM_CASES_TAC `ns:num list = []` THENL
     [DISJ2_TAC THEN DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`op:lh_role`;`c:num`] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`c:num`;`ns:num list`] THEN
    MP_TAC(SPECL [`lh_record_run [] xs`;`a:lh_tx#lh_item list#(lh_item list)list`;
      `op:lh_role`;`c:num`;`n:num`;`t:lh_term`;`b:lh_body`;`limit:num`;
      `lh_record_run [] l`;`ns:num list`] LH_BUILTIN_ISSUE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_MESON_TAC[]; REWRITE_TAC[LH_OUT_CONTRIBUTION;MEM_APPEND] THEN MESON_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `~lh_inductive_record a` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LH_INDUCTIVE_RECORD; distinctness "lh_tx"]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP
    (ASSUME `lh_global c ns IN lh_vocab (lh_record_out (lh_record_run [] xs) a)`)
    o SPEC `lh_global c ns` o GEN_REWRITE_RULE I [LH_AGREES]) THEN
  ASM_SIMP_TAC[LH_ADVANCE;LH_DECIDE;LH_HANDLER_OTHER]);;
