(* Membership induction supplies counting from the actual stored field. *)
let LH_PUBLIC_BELOW = prove
 (`!k:num->A->bool a f j xs y. oc_sizes k /\ lh_public_node k a f j xs /\ MEM y xs
    ==> TC (lh_mem k) y a`,
  REWRITE_TAC[LH_PUBLIC_NODE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_tuple k [lh_family (k:num->A->bool) f us m h;p;lh_nat k j]`;
    `xs:A list`] LH_NODE_BELOW) THEN
  ASM_SIMP_TAC[LH_TUPLE_VALID; ALL; LH_NAT_VALID; LH_FAMILY_VALID] THEN ASM_MESON_TAC[]);;

let LH_PUBLIC_COUNTING = prove
 (`!k:num->A->bool f d z s.
    oc_sizes k /\ lh_public_node k z f 0 [] /\
    (!x. x IN d ==> lh_public_node k (s x) f 1 [x]) /\
    (!a. a IN d <=> a = z \/ ?x. x IN d /\ a = s x)
    ==> lh_counting d z s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_COUNTING] THEN
  FIRST_ASSUM(fun th -> if not (is_iff(snd(dest_forall(concl th)))) then failwith "cases"
    else ASSUME_TAC(GEN_ALL(fst(EQ_IMP_RULE(SPEC_ALL th)))) THEN
         ASSUME_TAC(GEN_ALL(snd(EQ_IMP_RULE(SPEC_ALL th))))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[LH_PUBLIC_NODE_UNIQUE; NOT_CONS_NIL]];
    MAP_EVERY X_GEN_TAC [`x:A`;`y:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`(s:A->A) y`;`f:num`;`1`;`[x:A]`;`f:num`;`1`;`[y:A]`]
      LH_PUBLIC_NODE_UNIQUE) THEN ASM_REWRITE_TAC[CONS_11] THEN ASM_MESON_TAC[];
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (MATCH_MP (fst(EQ_IMP_RULE(SPEC_ALL WF_IND))) (MATCH_MP LH_TC_WF
      (ASSUME `oc_sizes (k:num->A->bool)`))) THEN
    X_GEN_TAC `a:A` THEN REPEAT DISCH_TAC THEN
    FIRST_ASSUM(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) o
      C MATCH_MP (ASSUME `a:A IN d`) o SPEC `a:A`) THEN
    ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `TC (lh_mem k) (x:A) a` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_PUBLIC_BELOW THEN
      MAP_EVERY EXISTS_TAC [`f:num`;`1`;`[x:A]`] THEN ASM_SIMP_TAC[MEM];
      ASM_MESON_TAC[]]]);;

let LH_TWO_MAKE_CASES = prove
 (`!k:num->A->bool c b w d t z s.
    oc_sizes k /\
    lh_local_laws k 1 (lh_family k c [] 0 1) [] []
      (lh_ctor_meanings k w b (\j. lh_star k)
        (lh_fam c [] [] (lh_succ lh_zero) [lh_con z [] [] [];lh_con s [] d []]))
      (w (lh_global c []) []) t
    ==> let a = w (lh_global c []) [] in
        a IN lh_class k 1 /\
        (!x. x IN lh_el k a <=> x = lh_make k 1 a 0 [] \/
              ?ys u. lh_walk_fields k w b (\j. lh_star k) d ys u /\ x = lh_make k 1 a 1 ys) /\
        (!j ys. ALL (lh_valid k) ys ==> lh_public_node k (lh_make k 1 a j ys) c j ys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[ARITH_RULE `0 < 1`]
    (SPEC `1` (SPEC `k:num->A->bool` LH_LOCAL_MAKE)))) THEN
  REWRITE_TAC[LH_CTOR_MEANINGS; LH_CTORS; MAP; LENGTH; ARITH_RULE `j < SUC(SUC 0) <=> j = 0 \/ j = 1`] THEN
  REPEAT STRIP_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [FIRST_ASSUM(fun th -> if is_iff(snd(dest_forall(concl th))) then
      GEN_REWRITE_TAC LAND_CONV [th] else failwith "cases") THEN
    REWRITE_TAC[RIGHT_OR_DISTRIB; EXISTS_OR_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM2] THEN
    REWRITE_TAC[num_CONV `1`; EL; HD; TL; LH_CTOR_MEANING; LH_FIELDS; LH_RESULTS;
                LH_WALK_FIELDS; MAP; RIGHT_EXISTS_AND_THM; EXISTS_REFL; UNWIND_THM2;
                LEFT_EXISTS_AND_THM];
    ASM_MESON_TAC[]]);;

let LH_MAKE_COUNTING = prove
 (`!k:num->A->bool c b w t z s.
    let a = w (lh_global c []) [] in
    oc_sizes k /\
    lh_local_laws k 1 (lh_family k c [] 0 1) [] []
      (lh_ctor_meanings k w b (\j. lh_star k)
        (lh_fam c [] [] (lh_succ lh_zero)
          [lh_con z [] [] [];lh_con s [] [lh_assume (lh_const_tm c [])] []]))
      a t
    ==> a IN lh_class k 1 /\
        lh_counting (lh_el k a) (lh_make k 1 a 0 []) (\x. lh_make k 1 a 1 [x])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] (MATCH_MP LH_TWO_MAKE_CASES th))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LH_PUBLIC_COUNTING THEN MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`c:num`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ALL];
    GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ALL] THEN ASM_MESON_TAC[LH_ELEMENT_VALID];
    GEN_TAC THEN FIRST_ASSUM(fun th -> if is_iff(snd(dest_forall(concl th))) then
      GEN_REWRITE_TAC LAND_CONV [th] else failwith "cases") THEN
    REWRITE_TAC[LH_WALK_FIELDS; LH_ENTRY_INJ; LH_EVAL; MAP; UNWIND_THM1; UNWIND_THM2] THEN
    MESON_TAC[prove
     (`!k:num->A->bool w b d c. lh_eval k w b d (lh_const_tm c []) = w (lh_global c []) []`,
      REWRITE_TAC[LH_EVAL;MAP])]]);;

let LH_MAKE_BOOLEANS = prove
 (`!k:num->A->bool c b w t z s.
    let a = w (lh_global c []) [] in
    oc_sizes k /\
    lh_local_laws k 1 (lh_family k c [] 0 1) [] []
      (lh_ctor_meanings k w b (\j. lh_star k)
        (lh_fam c [] [] (lh_succ lh_zero)
          [lh_con z [] [] [];lh_con s [] [] []]))
      a t
    ==> a IN lh_class k 1 /\
        lh_coords (lh_el k a) (\p. if p then lh_make k 1 a 1 [] else lh_make k 1 a 0 [])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF;LH_WALK_FIELDS;
      RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM; EXISTS_REFL; UNWIND_THM2]
      (MATCH_MP LH_TWO_MAKE_CASES th))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LH_BOOL_COORDS THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> MAP_EVERY (fun i -> ASSUME_TAC(REWRITE_RULE[ALL]
      (ISPECL [i;`[]:A list`] th))) [`0`;`1`]) THEN
    ASM_MESON_TAC[LH_PUBLIC_NODE_UNIQUE; ARITH_RULE `~(0 = 1)`];
    FIRST_ASSUM ACCEPT_TAC]);;
