(* A record has finite positive evidence. Parameterize everything by
   one varying set, which can itself be a disjoint union of many tables. *)
let LH_NEED = new_definition
 `lh_need (p:(X->bool)->bool) <=>
    !s. p s ==> ?u. FINITE u /\ u SUBSET s /\ !v. u SUBSET v ==> p v`;;

let LH_FLOW = new_definition
 `lh_flow (f:(X->bool)->Y->bool) <=> !y. lh_need (\s. y IN f s)`;;

let LH_NEED_CONST = prove
 (`!p. lh_need (\s:X->bool. p)`,
  REWRITE_TAC[LH_NEED] THEN MESON_TAC[EMPTY_SUBSET; FINITE_EMPTY]);;

let LH_NEED_IN = prove
 (`!x:X. lh_need (\s. x IN s)`,
  REWRITE_TAC[LH_NEED] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `{x:X}` THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET]);;

let LH_NEED_AND = prove
 (`!p q:(X->bool)->bool. lh_need p /\ lh_need q ==> lh_need (\s. p s /\ q s)`,
  REWRITE_TAC[LH_NEED] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:X->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:X->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th -> if is_exists(rand(concl(SPEC `s:X->bool` th)))
    then MP_TAC(SPEC `s:X->bool` th) else failwith "need") THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:X->bool` STRIP_ASSUME_TAC) THEN EXISTS_TAC `u UNION v:X->bool` THEN
  ASM_SIMP_TAC[FINITE_UNION; UNION_SUBSET]);;

let LH_NEED_OR = prove
 (`!p q:(X->bool)->bool. lh_need p /\ lh_need q ==> lh_need (\s. p s \/ q s)`,
  REWRITE_TAC[LH_NEED] THEN MESON_TAC[]);;

let LH_NEED_EXISTS = prove
 (`!p:Y->(X->bool)->bool. (!x. lh_need (p x)) ==> lh_need (\s. ?x. p x s)`,
  REWRITE_TAC[LH_NEED] THEN MESON_TAC[]);;

let LH_NEED_FINITE = prove
 (`!u:Y->bool f:(X->bool)->Y->bool.
    FINITE u /\ lh_flow f ==> lh_need (\s. u SUBSET f s)`,
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[EMPTY_SUBSET; LH_NEED_CONST; INSERT_SUBSET; LH_FLOW] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_NEED_AND THEN ASM_SIMP_TAC[]);;

let LH_FLOW_MONO = prove
 (`!f:(X->bool)->Y->bool. lh_flow f ==> !s t. s SUBSET t ==> f s SUBSET f t`,
  REWRITE_TAC[LH_FLOW; LH_NEED] THEN MESON_TAC[SUBSET_TRANS; SUBSET]);;

let LH_FLOW_FINITE = prove
 (`!f:(X->bool)->Y->bool s y.
    lh_flow f ==> (y IN f s <=> ?u. FINITE u /\ u SUBSET s /\ y IN f u)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[LH_FLOW; LH_NEED; SUBSET_REFL];
    ASM_MESON_TAC[LH_FLOW_MONO; SUBSET]]);;

let LH_FLOW_UNION = prove
 (`!f:(X->bool)->Y->bool d.
    lh_flow f /\ ~(d = {}) /\
    (!s t. s IN d /\ t IN d ==> ?u. u IN d /\ s SUBSET u /\ t SUBSET u)
    ==> f (UNIONS d) = UNIONS (IMAGE f d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[EXTENSION; UNIONS_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:Y` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:(X->bool)->Y->bool`;`UNIONS d:X->bool`;`y:Y`] LH_FLOW_FINITE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:X->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`d:(X->bool)->bool`;`u:X->bool`] FINITE_SUBSET_UNIONS_DIRECTED_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `v:X->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `v:X->bool` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_FLOW_MONO; SUBSET];
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_FLOW_MONO; SUBSET; IN_UNIONS]]);;

let LH_FLOW_COMPOSE = prove
 (`!f:(Y->bool)->Z->bool g:(X->bool)->Y->bool.
    lh_flow f /\ lh_flow g ==> lh_flow (\s. f (g s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_FLOW; LH_NEED] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:(Y->bool)->Z->bool`;`(g:(X->bool)->Y->bool) s`;`y:Z`] LH_FLOW_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:Y->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`u:Y->bool`;`g:(X->bool)->Y->bool`] LH_NEED_FINITE) THEN
  ASM_REWRITE_TAC[LH_NEED] THEN DISCH_THEN(MP_TAC o SPEC `s:X->bool`) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_FLOW_MONO; SUBSET]);;

let LH_FLOW_BASE = prove
 (`(!u:Y->bool. lh_flow (\s:X->bool. u)) /\ lh_flow (\s:X->bool. s) /\
   (!i:num. lh_flow (\s:num#X->bool. lh_slice s i))`,
  REWRITE_TAC[LH_FLOW; LH_SLICE; IN_ELIM_THM; LH_NEED_CONST; LH_NEED_IN]);;

let LH_TABLES = new_definition
 `lh_tables (f:(X->bool)->X->bool) = UNIONS (IMAGE (\n. ITER n f {}) (:num))`;;

let LH_TABLE_CHAIN = prove
 (`!f:(X->bool)->X->bool. lh_flow f ==>
    !m n. m <= n ==> ITER m f {} SUBSET ITER n f {}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ITER; EMPTY_SUBSET] THEN INDUCT_TAC THEN
  REWRITE_TAC[ARITH_RULE `~(SUC m <= 0)`; LE_SUC; ITER] THEN ASM_MESON_TAC[LH_FLOW_MONO]);;

let LH_TABLES_FIXED = prove
 (`!f:(X->bool)->X->bool. lh_flow f ==> f (lh_tables f) = lh_tables f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_TABLES] THEN
  MP_TAC(ISPECL [`f:(X->bool)->X->bool`;
    `IMAGE (\n. ITER n (f:(X->bool)->X->bool) {}) (:num)`] LH_FLOW_UNION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; UNIV_NOT_EMPTY; FORALL_IN_IMAGE_2; IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`m:num`;`n:num`] THEN
    EXISTS_TAC `ITER (m+n) (f:(X->bool)->X->bool) {}` THEN
    ASM_SIMP_TAC[LH_TABLE_CHAIN; LE_ADD; ARITH_RULE `n <= m+n`] THEN
    REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN REWRITE_TAC[UNIONS_IMAGE; EXTENSION; IN_ELIM_THM; IN_UNIV; o_THM] THEN
  X_GEN_TAC `x:X` THEN EQ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THENL
   [EXISTS_TAC `SUC n` THEN ASM_REWRITE_TAC[ITER];
    POP_ASSUM MP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[ITER; NOT_IN_EMPTY] THEN MESON_TAC[]]);;

let LH_TABLES_INDUCT = prove
 (`!f:(X->bool)->X->bool p.
    p {} /\ (!s. p s ==> p (f s))
    ==> !x. x IN lh_tables f ==> ?s. p s /\ x IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. (p:(X->bool)->bool) (ITER n f {})` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ITER];
    REWRITE_TAC[LH_TABLES; IN_UNIONS; IN_IMAGE; IN_UNIV] THEN ASM_MESON_TAC[]]);;

let LH_NEED_GUARD = prove
 (`!a p:(X->bool)->bool. (a ==> lh_need p) ==> lh_need (\s. a /\ p s)`,
  REWRITE_TAC[LH_NEED] THEN MESON_TAC[]);;

let LH_FLOW_ASK = prove
 (`!s u:(X->bool)->A lh_note->bool x.
    lh_flow s /\ lh_flow u ==> lh_flow (\v. lh_ask (s v) x (u v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_FLOW; LH_ASK; IN_ELIM_THM] THEN
  GEN_TAC THEN MATCH_MP_TAC LH_NEED_EXISTS THEN GEN_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC LH_NEED_GUARD THEN DISCH_TAC THEN MATCH_MP_TAC LH_NEED_AND THEN
  CONJ_TAC THENL [MATCH_MP_TAC LH_NEED_FINITE THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[LH_FLOW]) THEN ASM_REWRITE_TAC[]]);;

let LH_FLOW_MASK = prove
 (`!N:A->bool x s:(X->bool)->A lh_note->bool.
    lh_flow s ==> lh_flow (\v. lh_mask N x (s v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_MASK] THEN ASM_CASES_TAC `(N:A->bool) x` THEN
  ASM_REWRITE_TAC[LH_FLOW_BASE; ETA_AX]);;

let LH_FLOW_TABULATE = prove
 (`!N:A->bool d b:(X->bool)->A->(A lh_note->bool)->A lh_note->bool.
    (!x f. lh_flow (\v. b v x f)) ==> lh_flow (\v. lh_tabulate N d (b v))`,
  REWRITE_TAC[LH_FLOW; LH_TABULATE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  REPEAT (MATCH_MP_TAC LH_NEED_EXISTS THEN GEN_TAC THEN BETA_TAC) THEN
  REPEAT (MATCH_MP_TAC LH_NEED_GUARD THEN DISCH_TAC) THEN
  MATCH_MP_TAC LH_NEED_AND THEN ASM_REWRITE_TAC[LH_NEED_CONST]);;

let LH_FLOW_PRODUCT = prove
 (`!a:A d b:(X->bool)->A->A lh_note->bool.
    (!x. lh_flow (\v. b v x)) ==> lh_flow (\v. lh_product_notes a d (b v))`,
  REWRITE_TAC[LH_FLOW; LH_PRODUCT_NOTES; IN_INSERT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_NEED_OR THEN REWRITE_TAC[LH_NEED_CONST] THEN
  REPEAT (MATCH_MP_TAC LH_NEED_EXISTS THEN GEN_TAC THEN BETA_TAC) THEN
  MATCH_MP_TAC LH_NEED_GUARD THEN DISCH_TAC THEN MATCH_MP_TAC LH_NEED_AND THEN
  ASM_REWRITE_TAC[LH_NEED_CONST]);;

let LH_FLOW_SELECT = prove
 (`!s:(X->bool)->A lh_note->bool j i.
    lh_flow s ==> lh_flow (\v. lh_select_notes j i (s v))`,
  REWRITE_TAC[LH_FLOW; LH_SELECT_NOTES; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  REPEAT (MATCH_MP_TAC LH_NEED_EXISTS THEN GEN_TAC THEN BETA_TAC) THEN
  MATCH_MP_TAC LH_NEED_GUARD THEN DISCH_TAC THEN MATCH_MP_TAC LH_NEED_AND THEN
  ASM_REWRITE_TAC[LH_NEED_CONST]);;

let LH_FLOW_READ = prove
 (`!s:(X->bool)->A lh_note->bool j b.
    lh_flow s /\ (!xs u. lh_flow (\v. b v xs u))
    ==> lh_flow (\v. lh_read_notes j (s v) (b v))`,
  REWRITE_TAC[LH_FLOW; LH_READ_NOTES; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  REPEAT (MATCH_MP_TAC LH_NEED_EXISTS THEN GEN_TAC THEN BETA_TAC) THEN
  MATCH_MP_TAC LH_NEED_GUARD THEN DISCH_TAC THEN MATCH_MP_TAC LH_NEED_AND THEN
  ASM_REWRITE_TAC[]);;

let LH_FLOW_BUILD = prove
 (`!s:(X->bool)->num#A lh_note->bool j xs.
    lh_flow s ==> lh_flow (\v. lh_build_notes j xs (s v))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_FLOW; LH_BUILD_NOTES; IN_ELIM_THM] THEN
  GEN_TAC THEN MATCH_MP_TAC LH_NEED_EXISTS THEN GEN_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC LH_NEED_GUARD THEN DISCH_TAC THEN MATCH_MP_TAC LH_NEED_AND THEN
  ASM_SIMP_TAC[LH_NEED_CONST; LH_NEED_FINITE]);;
