let LH_GRANTED_CTOR = prove
 (`!k:num->A->bool y e f j i c qs ds js.
    lh_ctor_data k y e /\ lh_listed e f /\ j < LENGTH (lh_ctors f) /\
    EL j (lh_ctors f) = lh_con c qs ds js /\ MEM (lh_checked c [i]) e
    ==> ?v r. oc_sizes k /\ r 0 = i /\
        v (lh_global (lh_name f) [i]) = y (lh_global (lh_name f) [i]) /\
        !xs u ys p. lh_walk_fields k v r (\m. lh_star k) qs xs u /\
          lh_walk_fields k v r u ds ys p ==>
          let a = lh_eval k v r p (lh_result_term 1 f ds js) in
          lh_run_args k (y (lh_global c [i]) []) (APPEND xs ys) =
            lh_make k (lh_leval r (lh_height f)) a j ys /\
          lh_make k (lh_leval r (lh_height f)) a j ys IN lh_el k a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:lh_family` o GEN_REWRITE_RULE I [LH_CTOR_DATA]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[LH_KEEPS_CTOR; LH_CNAME] THEN DISCH_THEN(MP_TAC o SPEC `[i:num]`) THEN
  ASM_REWRITE_TAC[injectivity "lh_ctor"] THEN STRIP_TAC THEN
  MAP_EVERY (fun tm -> SUBST_ALL_TAC(SYM(ASSUME tm)))
    [`c:num = c'`;`qs:lh_entry list = qs'`;`ds:lh_entry list = ds'`;`js:lh_term list = js'`] THEN
  SUBGOAL_THEN `m = 1` SUBST_ALL_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `LENGTH:num list->num` o check
       (fun th -> is_eq(concl th) && rhs(concl th) = `[i:num]`)) THEN
    REWRITE_TAC[LENGTH_LIST_OF_SEQ;LENGTH;GSYM (num_CONV `1`)]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:num->num) 0 = i` ASSUME_TAC THENL
   [UNDISCH_TAC `list_of_seq (b:num->num) 1 = [i]` THEN
    REWRITE_TAC[num_CONV `1`;list_of_seq;APPEND;CONS_11]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_SITE_HEADER_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  MAP_EVERY EXISTS_TAC [`v:lh_symbol->A list->A`;`b:num->num`] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e':lh_item list`;`1`;`b:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;
    `f:lh_family`;`j:num`;`c:num`;`qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CONSTRUCTOR_TERMINAL)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_LIVE];
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ASSUME `list_of_seq (b:num->num) 1 = [i]`] o
      CONJUNCT1 o MATCH_MP LH_SITE_HEADER_VALUE) THEN ASM_REWRITE_TAC[]]);;
