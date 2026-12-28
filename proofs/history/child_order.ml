(* A field number counts every field. A hypothesis number counts only
   children, including children with an empty set of legal inputs. *)
let LH_ENUM_TAIL = prove
 (`!z:A zs. lh_enum (CONS z zs) = CONS 0 (MAP SUC (lh_enum zs))`,
  REWRITE_TAC[LH_ENUM; LENGTH; MAP_LIST_OF_SEQ] THEN REPEAT GEN_TAC THEN
  SPEC_TAC (`LENGTH (zs:A list)`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[list_of_seq; I_THM; APPEND]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [list_of_seq] THEN
  ASM_REWRITE_TAC[APPEND; o_THM; I_THM] THEN REWRITE_TAC[list_of_seq; o_THM; I_THM]);;

let LH_CHILD_TAIL = prove
 (`!sh ss. lh_children (CONS sh ss) =
    if sh = lh_plain then MAP SUC (lh_children ss)
    else CONS 0 (MAP SUC (lh_children ss))`,
  REWRITE_TAC[LH_CHILDREN; LH_ENUM_TAIL; FILTER; FILTER_MAP; o_DEF; EL; HD; TL] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let LH_CHILD_ORDER = prove
 (`!zs k:num->A->bool v e m r cap p q fs ps h g c u own js ss slots rs d x j a.
    lh_field_trace e m r cap p q fs ps h g c u own js zs ss slots rs
    ==> LENGTH (lh_assemble k v d slots j x a T) = LENGTH (lh_children ss) /\
        !l. l < LENGTH (lh_children ss) ==>
            let n = EL l (lh_children ss) in
            ?z i ds ts. lh_branch_at k d slots x n z i ds ts /\
              EL l (lh_assemble k v d slots j x a T) =
              lh_curry_inputs k v z ds (a o lh_pair k (lh_nat k (j+n)))`,
  let next c u d x = FIRST_X_ASSUM(MP_TAC o SPECL
    [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`e:lh_item list`;`m:num`;`r:num->num`;
     `cap:num`;`p:lh_goal->bool`;`q:lh_goal->bool`;`fs:lh_family list`;`ps:lh_entry list`;
     `h':lh_level`;`lh_ext g a'`;c;u;`own:num`;`js:lh_term list`;`rest:lh_shape list`;
     `tail:lh_slot list`;`rs:lh_term list`;d;x;`SUC j`;`a:A->A`]) in
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_FIELD_TRACE] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[LH_CHILDREN; LH_ENUM; LENGTH; list_of_seq; FILTER; LH_ASSEMBLE; LT];
    next `lh_ext c b` `lh_rup u` `lh_push (FST (lh_unpair (k:num->A->bool) x)) d`
      `SND (lh_unpair (k:num->A->bool) x)`;
    next `c:lh_entry list` `SUC o (u:num->num)` `d:num->A` `x:A`] THEN
  ASM_REWRITE_TAC[LH_ASSEMBLE; LH_SLOT_CASE; LET_DEF; LET_END_DEF; LH_CHILD_TAIL;
    distinctness "lh_shape"; LENGTH_MAP; LENGTH; LH_BRANCH_AT] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN ASM_REWRITE_TAC[] THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_MAP; ADD_CLAUSES; SUC_INJ; UNWIND_THM2] THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `l < LENGTH (lh_children rest)`) o SPEC `l:num`) THEN MESON_TAC[];
    X_GEN_TAC `l:num` THEN SPEC_TAC (`l:num`,`l:num`) THEN INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; LT_SUC; ADD_CLAUSES] THENL
     [MESON_TAC[]; DISCH_TAC THEN ASM_SIMP_TAC[EL_MAP; ADD_CLAUSES; SUC_INJ; UNWIND_THM2] THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `l < LENGTH (lh_children rest)`) o SPEC `l:num`) THEN MESON_TAC[]]]);;

let LH_BRANCH_READ = prove
 (`!slots k:num->A->bool d x n u i es ts y j ys.
    oc_sizes k /\ lh_branch_at k d slots x n u i es ts /\
    lh_valid k y /\ n < LENGTH ys
    ==> lh_child_at k slots j ys (lh_pair k (lh_nat k (j+n)) y) =
        lh_read_inputs k es (EL n ys) y`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_BRANCH_AT]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`slot:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_BRANCH_AT; LH_SLOT_CASE; LH_CHILD_AT] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `ys:A list` list_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `z:A` (X_CHOOSE_THEN `zs:A list` SUBST1_TAC))) THEN
  REWRITE_TAC[LENGTH; ARITH_RULE `~(n < 0)`; TL; HD] THEN STRIP_TAC THEN
  ALL_TAC THENL
   [ASM_REWRITE_TAC[EL; TL; ARITH_RULE `j + SUC p = SUC j + p`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LT_SUC];
    ASM_SIMP_TAC[EL; HD; ADD_CLAUSES; LH_NUMBERED_PAIR];
    ASM_SIMP_TAC[LH_NUMBERED_PAIR; EL; TL; ARITH_RULE `~(j + SUC p = j)`;
      ARITH_RULE `j + SUC p = SUC j + p`; ARITH_RULE `~(SUC j + p = j)`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LT_SUC]]);;
