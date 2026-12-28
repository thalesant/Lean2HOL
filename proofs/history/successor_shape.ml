let LH_HEADER_PATH = prove
 (`!e m r cap fs c y t.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared e /\ lh_indexed e /\ lh_fresh e (lh_names fs) /\ MEM c (MAP lh_name fs) /\
    lh_path (lh_derives exp m r cap) [] (lh_const_tm c []) y t
    ==> y = lh_const_tm c []`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_PATH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RTC_CASES_R]) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (ACCEPT_TAC o SYM) (X_CHOOSE_THEN `x:lh_term` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `[]:lh_entry list`;`\p. p = lh_const_tm c []`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_NEUTRAL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_BINDERS;ALL] THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`c:num`;`[]:lh_level list`;`[]:lh_term list`] THEN
    ASM_REWRITE_TAC[LH_APPS;LH_CALL];
    DISCH_THEN(MP_TAC o SPECL [`lh_const_tm c []`;`0`;`[]:lh_term list`;`x:lh_term`;`t:lh_term`] o
      CONJUNCT2) THEN ASM_REWRITE_TAC[LH_WEAKEN; LH_RENAME; LH_APPS] THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_MESON_TAC[]]);;

let LH_SUCCESSOR_EXPOSE = prove
 (`!e r cap c z s h bs sh.
    let fs = [lh_nat_family c z s] in
    let exp = APPEND e (lh_permit r (lh_headers 0 fs)) in
    lh_prepared e /\ lh_indexed e /\ lh_fresh e (lh_names fs) /\
    lh_expose exp 0 r cap (lh_derives exp 0 r cap) (lh_derives e 0 r cap) fs [] h [] [] I
      (lh_const_tm c []) bs sh
    ==> sh = lh_child 0 [] []`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y t. lh_path (lh_derives
    (APPEND e (lh_permit r (lh_headers 0 [lh_nat_family c z s]))) 0 r cap) [] (lh_const_tm c []) y t
    ==> y = lh_const_tm c []` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HEADER_PATH) THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`0`;`r:num->num`;`cap:num`;`[lh_nat_family c z s]`;`t:lh_term`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[MAP;MEM;LH_NAME; LH_NAT_FAMILY]; ALL_TAC] THEN
  MP_TAC(ISPEC `bs:lh_entry list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (CHOOSE_THEN(CHOOSE_THEN SUBST_ALL_TAC))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_EXPOSE]) THENL
   [ALL_TAC; MESON_TAC[ASSUME `!y t. lh_path (lh_derives
     (APPEND e (lh_permit r (lh_headers 0 [lh_nat_family c z s]))) 0 r cap) [] (lh_const_tm c []) y t
     ==> y = lh_const_tm c []`; distinctness "lh_term"]] THEN
  STRIP_TAC THEN FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> ASSUME_TAC(MATCH_MP p q))) THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb (concl th) && rand(concl th) = `b:lh_term` &&
      fst(dest_const(fst(strip_comb(concl th)))) = "lh_absent")) THEN
    ASM_REWRITE_TAC[MAP; LH_NAT_FAMILY; LH_NAME; LH_ABSENT; MEM];
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_ENDPOINT]) THEN
    REWRITE_TAC[LENGTH; ARITH_RULE `i < SUC 0 <=> i = 0`; LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) && rand(concl th) = `js:lh_term list` &&
      fst(dest_const(fst(strip_comb(concl th)))) = "lh_compact_args")) THEN
    ASM_REWRITE_TAC[EL;HD;LH_INDICES;LH_NAT_FAMILY;LH_COMPACT_ARGS] THEN MESON_TAC[]]);;

let LH_SUCCESSOR_SHAPES = prove
 (`!e r cap c z s h v.
    let fs = [lh_nat_family c z s] in
    let exp = APPEND e (lh_permit r (lh_headers 0 fs)) in
    lh_prepared e /\ lh_indexed e /\ lh_fresh e (lh_names fs) /\
    lh_positive e exp 0 r cap fs [] h [v]
    ==> lh_shapes v = [[];[lh_child 0 [] []]]`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `0` o CONJUNCT2 o GEN_REWRITE_RULE I [LH_POSITIVE]) THEN
  REWRITE_TAC[LENGTH; LT_0; EL; HD] THEN
  DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(SYM(CONJUNCT1(MATCH_MP LH_ORDERED_AT th)))) THEN
  let eqs = REWRITE_CONV[LH_NAT_FAMILY; LH_CTORS] `lh_ctors (lh_nat_family c z s)` in
  REWRITE_TAC[eqs; LENGTH; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ALL2;LH_FIELDS;LH_POS_FIELDS;LH_ENTRY_INJ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN
     (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))))) THEN
  SUBST_ALL_TAC (ASSUME `a' = lh_const_tm c []`) THEN
  SUBGOAL_THEN `sh = lh_child 0 [] []` ASSUME_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_SUCCESSOR_EXPOSE) THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`r:num->num`;`cap:num`;`c:num`;`z:num`;`s:num`;
      `h:lh_level`;`bs:lh_entry list`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[distinctness "lh_shape"] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let LH_NAT_EXPANDS = prove
 (`!e c z s p q g.
    lh_expand_fam e [c] p q I (lh_nat_family c z s) g ==> g = lh_nat_family c z s`,
  REWRITE_TAC[LH_NAT_FAMILY; LH_EXPAND_FAM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SYM o CONJUNCT1 o MATCH_MP LH_ORDERED_AT) THEN
  REWRITE_TAC[LENGTH; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) && rand(concl th) = `ds:lh_ctor list`)) THEN
  ASM_REWRITE_TAC[ALL2;LH_EXPAND_CTOR;LENGTH;LENGTH_EQ_CONS;LENGTH_EQ_NIL;I_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
    lhand(lhs(concl th)) = `es':lh_entry list`)) THEN
  MP_TAC(ISPEC `h'':lh_entry` (cases "lh_entry")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THEN
  ASM_REWRITE_TAC[LH_CLOSE; ITLIST; LH_BIND; LH_WALK; LH_PAIR_WALK; LH_APPS; LH_VISIT;
    LET_DEF;LET_END_DEF; LENGTH; LE; LH_FIRST_N; LH_CALL; LH_TERM_INJ; distinctness "lh_term"] THEN
  COND_CASES_TAC THENL
   [ASM_MESON_TAC[list_of_seq; ALL; LENGTH_EQ_NIL; LENGTH_LIST_OF_SEQ; ARITH_RULE `n <= 0 ==> n = 0`]; REWRITE_TAC[] THEN MESON_TAC[]]);;
