let LH_MAJOR_CODE = prove
 (`!k:num->A->bool y rho d vs i ls ix.
    let a = EL i vs in
    let u = lh_row_values (lh_row_values d ls) ix in
    let n = LENGTH ix in
    lh_eval k y rho u
       (lh_call (lh_name (lh_owner a)) (lh_levels a)
         (APPEND (MAP (lh_weaken (n+LENGTH ls)) (lh_fixed_args a)) (lh_vars n 0))) =
    lh_public_code k y rho d vs (i,ix)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PUBLIC_CODE; FST; SND; LH_RUN_CALL;
    LH_RUN_APPEND; MAP_APPEND] THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `lh_shifted (d:num->A) (LENGTH (ix:A list) + LENGTH (ls:A list))
      (lh_row_values (lh_row_values d ls) ix)` ASSUME_TAC THENL
   [REWRITE_TAC[LH_SHIFTED; GSYM LH_STACK_APPEND] THEN
    ONCE_REWRITE_TAC[SPECL [`LENGTH (ix:A list)`;`LENGTH (ls:A list)`] ADD_SYM] THEN
    MP_TAC(ISPECL [`d:num->A`;`APPEND (ls:A list) ix`] LH_STACK_SHIFT) THEN
    REWRITE_TAC[LENGTH_APPEND]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LH_SHIFTED_ARGS th]) THEN
  REWRITE_TAC[LH_VARS; GSYM MAP_REVERSE; MAP_LIST_OF_SEQ; o_DEF; LH_EVAL; ADD_CLAUSES;
    ETA_AX; LH_STACK_TOP]);;

let LH_MOTIVE_ELIM = prove
 (`!k:num->A->bool y rho d vs i v ls is h f.
    let es = lh_indices (lh_spec (EL i vs)) and public = lh_public_code k y rho d vs in
    oc_sizes k /\ i = LENGTH ls /\ lh_class_path k y rho d es is /\
    (!ix u. lh_walk_fields k y rho d es ix u ==> public (i,ix) IN lh_class k h) /\
    f IN lh_el k (lh_eval k y rho (lh_row_values d ls) (lh_motive vs v i))
    ==> !ix u x. lh_walk_fields k y rho d es ix u /\ x IN lh_el k (public (i,ix))
        ==> lh_app k (lh_run_args k f ix) x IN lh_class k (lh_leval rho v)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let sh = `lh_tren (\j. i+j) (lh_indices (lh_spec (EL i vs)))`
  and d = `lh_row_values (d:num->A) ls` in
  let t = `lh_call (lh_name (lh_owner (EL i vs))) (lh_levels (EL i vs))
    (APPEND (MAP (lh_weaken (LENGTH (lh_indices (lh_spec (EL i vs))) + i))
     (lh_fixed_args (EL i vs))) (lh_vars (LENGTH (lh_indices (lh_spec (EL i vs)))) 0))` in
  let one = mk_list([mk_comb(`lh_assume`,t)],`:lh_entry`) in
  let data = [`k:num->A->bool`;`y:lh_symbol->A list->A`;`rho:num->num`] in
  SUBGOAL_THEN
   `!ix. lh_walk_fields (k:num->A->bool) y rho d (lh_indices (lh_spec (EL i vs))) ix
             (lh_row_values d ix) ==>
      lh_eval k y rho (lh_row_values (lh_row_values d ls) ix)
        (lh_call (lh_name (lh_owner (EL i vs))) (lh_levels (EL i vs))
          (APPEND (MAP (lh_weaken (LENGTH (lh_indices (lh_spec (EL i vs))) + i))
           (lh_fixed_args (EL i vs))) (lh_vars (LENGTH (lh_indices (lh_spec (EL i vs)))) 0))) =
      lh_public_code k y rho d vs (i,ix)` (LABEL_TAC "read") THENL
   [GEN_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_WALK_STACK) THEN
    MP_TAC(ISPECL (data @ [`d:num->A`;`vs:lh_view list`;`i:num`;`ls:A list`;`ix:A list`]) LH_MAJOR_CODE) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_row_values (d:num->A) ls o (\j. i+j) = d` (LABEL_TAC "shift") THENL
   [ASM_REWRITE_TAC[LH_STACK_SHIFT]; ALL_TAC] THEN
  MP_TAC(ISPECL (data @ [d;sh;`is:num list`;one;`[h:num]`;`lh_sort_tm v`;
    `SUC (lh_leval rho v)`]) LH_PATH_PAIR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LH_TREN_PATH THEN USE_THEN "shift" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT GEN_TAC THEN DISCH_TAC] THEN
    FIRST_ASSUM(SUBST_ALL_TAC o CONJUNCT2 o MATCH_MP LH_WALK_STACK) THEN
    USE_THEN "shift" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[LH_WALK_TREN; th])) THEN
    UNDISCH_THEN `i = LENGTH (ls:A list)` (K ALL_TAC) THEN
    ASM_SIMP_TAC[LH_CLASS_PATH_CONS; LH_CLASS_PATH; LH_EVAL; LH_SORT_CLASS];
    DISCH_THEN(LABEL_TAC "apply")] THEN
  UNDISCH_THEN `i = LENGTH (ls:A list)` (K ALL_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(SUBST_ALL_TAC o CONJUNCT2 o MATCH_MP LH_WALK_STACK) THEN
  REMOVE_THEN "apply" (MP_TAC o SPECL [`ix:A list`;`lh_row_values (lh_row_values (d:num->A) ls) ix`;
    `[x:A]`;`lh_push (x:A) (lh_row_values (lh_row_values d ls) ix)`;`f:A`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[LH_WALK_TREN; LH_STACK_SHIFT];
      REWRITE_TAC[LH_WALK_FIELDS; LH_ENTRY_INJ; CONS_11] THEN
      CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN USE_THEN "read" (fun th -> ASM_SIMP_TAC[th]);
      RULE_ASSUM_TAC(REWRITE_RULE[LH_MOTIVE; LH_MAJOR_TEL; LET_DEF; LET_END_DEF; LH_EXT;
        LH_CLOSE; ITLIST_APPEND]) THEN REWRITE_TAC[LH_CLOSE] THEN FIRST_ASSUM ACCEPT_TAC];
    ASM_SIMP_TAC[LH_RUN_ARGS; LH_EVAL; LH_EL_POINTS]]);;
