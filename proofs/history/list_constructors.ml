let LH_LIST_NIL_AT = prove
 (`!k:num->A->bool y e c d g i a.
    let f = lh_list_family c d g in
    let l = lh_app k (y (lh_global c [i]) []) a in
    let z = lh_app k (y (lh_global d [i]) []) a in
    lh_ctor_data k y e /\ lh_listed e f /\ MEM (lh_checked d [i]) e /\
    a IN lh_class k (SUC i)
    ==> z = lh_make k (SUC i) l 0 [] /\ z IN lh_el k l`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_TWICE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;
     `lh_list_family c d g`;`0`;`i:num`;`d:num`;
     `[lh_assume (lh_sort_tm (lh_succ (lh_param 0)))]`;
     `[]:lh_entry list`;`[]:lh_term list`] (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_GRANTED_CTOR)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LH_LIST_FAMILY;LET_DEF;LET_END_DEF;LH_NAME;LH_PARS;LH_INDICES;
    LH_CTORS; LH_HEIGHT; LENGTH; LT; EL; HD; TL; LH_CNAME;LH_LEVAL;num_CONV `1`] THEN
  DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  DISCH_THEN(MP_TAC o SPECL [`[a:A]`;`lh_push (a:A) (\p:num. lh_star (k:num->A->bool))`;
    `[]:A list`;`(lh_push (a:A) (\p:num. lh_star (k:num->A->bool)))`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[LH_WALK_FIELDS] THEN
      MAP_EVERY EXISTS_TAC [`lh_sort_tm (lh_succ (lh_param 0))`;`a:A`;`[]:A list`] THEN
      ASM_SIMP_TAC[LH_EVAL;LH_EL_POINTS;LH_LEVAL]; REWRITE_TAC[LH_WALK_FIELDS]]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_RESULT_TERM;LH_FORMALS;LH_VARS;LH_PARS;LH_NAME;LENGTH;REVERSE;
    LH_CALL;LH_APPS;LH_EVAL;LH_LEVAL;MAP;LH_PUSH;APPEND;LH_RUN_ARGS;list_of_seq;ADD_CLAUSES] THEN
  MESON_TAC[]);;

let LH_LIST_CONS_AT = prove
 (`!k:num->A->bool y e c d g i a x xs.
    let f = lh_list_family c d g in
    let l = lh_app k (y (lh_global c [i]) []) a in
    let z = lh_twice k (lh_app k (y (lh_global g [i]) []) a) x xs in
    lh_ctor_data k y e /\ lh_listed e f /\ MEM (lh_checked g [i]) e /\
    a IN lh_class k (SUC i) /\ x IN lh_el k a /\ xs IN lh_el k l
    ==> z = lh_make k (SUC i) l 1 [x;xs] /\ z IN lh_el k l`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_TWICE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;
     `lh_list_family c d g`;`1`;`i:num`;`g:num`;
     `[lh_assume (lh_sort_tm (lh_succ (lh_param 0)))]`;
     `[lh_assume (lh_var 0);lh_assume (lh_call c [lh_param 0] [lh_var 1])]`;`[]:lh_term list`] (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_GRANTED_CTOR)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LH_LIST_FAMILY;LET_DEF;LET_END_DEF;LH_NAME;LH_PARS;LH_INDICES;
    LH_CTORS; LH_HEIGHT; LENGTH; LT; EL; HD; TL; LH_CNAME;LH_LEVAL;num_CONV `1`] THEN
  DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  DISCH_THEN(MP_TAC o SPECL [`[a:A]`;`lh_push (a:A) (\p:num. lh_star (k:num->A->bool))`;
    `[x:A;xs]`;`lh_push (xs:A) (lh_push x (lh_push (a:A) (\p:num. lh_star (k:num->A->bool))))`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[LH_WALK_FIELDS] THEN
      MAP_EVERY EXISTS_TAC [`lh_sort_tm (lh_succ (lh_param 0))`;`a:A`;`[]:A list`] THEN
      ASM_SIMP_TAC[LH_EVAL;LH_EL_POINTS;LH_LEVAL];
      REWRITE_TAC[LH_WALK_FIELDS] THEN
      MAP_EVERY EXISTS_TAC [`lh_var 0`;`x:A`;`[xs:A]`] THEN
      ASM_REWRITE_TAC[LH_EVAL;LH_PUSH] THEN
      MAP_EVERY EXISTS_TAC [`lh_call c [lh_param 0] [lh_var 1]`;`xs:A`;`[]:A list`] THEN
      ASM_REWRITE_TAC[LH_CALL;LH_APPS;LH_EVAL;LH_PUSH;MAP;LH_LEVAL;num_CONV `1`]]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_RESULT_TERM;LH_FORMALS;LH_VARS;LH_PARS;LH_NAME;LENGTH;REVERSE;
    LH_CALL;LH_APPS;LH_EVAL;LH_LEVAL;MAP;LH_PUSH;APPEND;LH_RUN_ARGS;list_of_seq;ADD_CLAUSES] THEN
  MESON_TAC[]);;

let LH_LIST_FIBRE = prove
 (`!k:num->A->bool y e c d g i a.
    let f = lh_list_family c d g in
    let l = lh_app k (y (lh_global c [i]) []) a in
    lh_ctor_data k y e /\ lh_listed e f /\ MEM (lh_checked d [i]) e /\
    a IN lh_class k (SUC i)
    ==> l IN lh_class k (SUC i) /\
        (!j ys. ALL (lh_valid k) ys ==> lh_public_node k (lh_make k (SUC i) l j ys) c j ys)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;
     `lh_list_family c d g`;`0`;`i:num`] LH_ISSUED_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[LH_LIST_FAMILY;LET_DEF;LET_END_DEF;LH_NAME;LH_PARS;LH_INDICES;
    LH_CTORS;LH_HEIGHT;LENGTH;LT;EL;HD;LH_CNAME;LH_LEVAL] THEN
  DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  DISCH_THEN(MP_TAC o SPECL [`[a:A]`;`lh_push a (\p:num. lh_star (k:num->A->bool))`;`[]:A list`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LH_WALK_FIELDS;LH_INDEX_SPINE] THEN
    MAP_EVERY EXISTS_TAC [`lh_sort_tm (lh_succ (lh_param 0))`;`a:A`;`[]:A list`] THEN
    ASM_SIMP_TAC[LH_EVAL;LH_EL_POINTS;LH_LEVAL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_RESTORED_CASES o CONJ (ASSUME `oc_sizes (k:num->A->bool)`)) THEN
  ASM_REWRITE_TAC[LH_RUN_ARGS;APPEND;LT_0] THEN MESON_TAC[]);;
