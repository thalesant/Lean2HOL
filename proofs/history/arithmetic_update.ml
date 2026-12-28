let LH_ARITHMETIC_VALUE = prove
 (`!k:num->A->bool v e en bt op r d.
    oc_sizes k /\ lh_operations k v e en bt /\ (lh_compare op ==> lh_present e lh_bool_roles)
    ==> lh_operation_value k v e en bt op IN
        lh_el k (lh_eval k v r d (lh_arr_tm (lh_sym e lh_r_nat) (lh_arr_tm (lh_sym e lh_r_nat)
           (lh_sym e (if lh_compare op then lh_r_bool else lh_r_nat)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`e:lh_item list`;`en:num->A`;
      `bt:bool->A`;`op:lh_role`] LH_OPERATION_FULL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_OPERATIONS]; ALL_TAC] THEN
  REWRITE_TAC[LH_ARR_TM;LH_ARROW;LH_SYM;LH_VAL;LH_EVAL;LH_WEAKEN;LH_RENAME;MAP] THEN SIMP_TAC[]);;

let LH_EXTENDED_ARITHMETIC = prove
 (`!k:num->A->bool raw next limit l v out op c.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ty = lh_arr_tm (lh_sym e lh_r_nat) (lh_arr_tm (lh_sym e lh_r_nat)
              (lh_sym e (if lh_compare op then lh_r_bool else lh_r_nat))) in
    lh_arithmetic_prefix k raw handler limit l /\
    (!old w t. lh_inductive_record t ==> next old w t = w) /\
    lh_present e lh_nat_roles /\ (lh_compare op ==> lh_present e lh_bool_roles) /\
    ~MEM op lh_text_roles /\ ~MEM op lh_nat_roles /\ ~MEM op lh_bool_roles /\
    (!p. ~(p = op) ==> !i. MEM (lh_roleof p i) out <=> MEM (lh_roleof p i) e) /\
    lh_id_of out op = c /\ lh_agrees (lh_vocab e) w v /\
    v (lh_global c []) [] = lh_arithmetic_choice k w e op
    ==> lh_has_arithmetic k v out /\
        (!r d. v (lh_global c []) [] IN lh_el k (lh_eval k v r d ty)) /\
        (!x r d. lh_catalog e op c x ==> v (lh_global c []) [] = lh_eval k v r d x)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_ARITHMETIC_PREFIX] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_HERE)) THEN
  let e = `lh_record_run [] l` and w = `lh_prefix_table (k:num->A->bool) raw (lh_block_handler k next) l` in
  MP_TAC(ISPECL [`k:num->A->bool`;w;e;`op:lh_role`] LH_ARITHMETIC_CHOSEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;w;`v:lh_symbol->A list->A`;e;`op:lh_role`;`en:num->A`;
     `bt:bool->A`] LH_ARITHMETIC_AGREE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `(v:lh_symbol->A list->A) (lh_global c []) [] =
    lh_operation_value k v (lh_record_run [] l) en bt op` (LABEL_TAC "value") THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_ARITHMETIC_INSTALL THEN MAP_EVERY EXISTS_TAC
      [e;`op:lh_role`;`c:num`;`en:num->A`;`bt:bool->A`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN USE_THEN "value" SUBST1_TAC THEN MATCH_MP_TAC LH_ARITHMETIC_VALUE THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN DISCH_TAC THEN USE_THEN "value" SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;e;`op:lh_role`;`c:num`;`x:lh_term`;
      `en:num->A`;`bt:bool->A`] LH_CATALOG_COMPATIBLE) THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP
      (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_HERE)) THENL
     [MAP_EVERY X_GEN_TAC [`rho:num->num`;`b:num`;`y:lh_term`;`z:lh_term`;`a:lh_term`] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:num->A->bool`;w;`v:lh_symbol->A list->A`;e;`0`;`rho:num->num`;
        `b:num`;`[]:lh_entry list`;`y:lh_term`;`z:lh_term`;`a:lh_term`] LH_PRESERVE_EQUATION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_OPERATIONS] o
      check (fun th -> el 1 (snd(strip_comb(concl th))) = w)) THEN
    ASM_MESON_TAC[REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_NUM_REC]]);;

let LH_HISTORY_ARITHMETIC = prove
 (`!k:num->A->bool raw next limit l t op c n a b.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_builtin op c n a b /\ MEM op lh_ops /\
    (!old w t. lh_inductive_record t ==> next old w t = w) /\
    next e w t = lh_put w (lh_global c []) (lh_arithmetic_choice k w e op)
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_HERE)
    o CONJUNCT1 o GEN_REWRITE_RULE I [LH_ARITHMETIC_PREFIX]) THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A` and
    next = `next:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`
    and e = `lh_record_run [] l` and w = `lh_prefix_table (k:num->A->bool) raw (lh_block_handler k next) l`
    and t = `t:lh_tx#lh_item list#(lh_item list)list` in
  let v = `lh_advance (k:num->A->bool) raw (lh_block_handler k next) (lh_record_run [] l)
            (lh_prefix_table k raw (lh_block_handler k next) l) t` and
      out = `lh_record_out (lh_record_run [] l) t` in
  let info = [`limit:num`;e;t;`op:lh_role`;`c:num`;`n:num`;`a:lh_term`;`b:lh_body`] in
  MAP_EVERY (fun th -> MP_TAC(SPECL info (REWRITE_RULE[LET_DEF; LET_END_DEF] th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)]) [LH_BUILTIN_SHAPE;LH_BUILTIN_PAGES] THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> STRIP_ASSUME_TAC(MATCH_MP LH_ARITHMETIC_SCHEME (CONJ p q)))) THEN
  SUBGOAL_THEN (mk_eq(v,`lh_put (lh_prefix_table (k:num->A->bool) raw (lh_block_handler k next) l)
    (lh_global c []) (lh_arithmetic_choice k (lh_prefix_table k raw (lh_block_handler k next) l)
      (lh_record_run [] l) op)`)) (LABEL_TAC "advance") THENL
   [SUBGOAL_THEN `~lh_inductive_record t` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LH_INDUCTIVE_RECORD;distinctness "lh_tx"];
      ASM_SIMP_TAC[LH_ADVANCE; LH_DECIDE; LH_HANDLER_OTHER]]; ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_comb(`lh_agrees:(lh_symbol->bool)->(lh_symbol->A list->A)->(lh_symbol->A list->A)->bool`,
    [mk_comb(`lh_vocab`,e);w;v])) ASSUME_TAC THENL
   [USE_THEN "advance" SUBST1_TAC THEN MATCH_MP_TAC LH_PUT_AGREES THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [k;raw;next;`limit:num`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;v;out;
    `op:lh_role`;`c:num`] (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_EXTENDED_ARITHMETIC)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "advance" SUBST1_TAC THEN REWRITE_TAC[LH_PUT]; STRIP_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_ADVANCE) THEN
  MAP_EVERY EXISTS_TAC (tl(tl(tl info))) THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC LH_UNCHANGED_QUOTIENT THEN MAP_EVERY EXISTS_TAC [w;e;`op:lh_role`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBST_ALL_TAC(ASSUME `n = 0`) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `a:lh_term`)) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `b:lh_body`)) THEN
    REWRITE_TAC[list_of_seq;distinctness "lh_body";injectivity "lh_body"] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
