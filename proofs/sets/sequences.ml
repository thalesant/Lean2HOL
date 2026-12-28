(* Section 2.2. The zero and successor codes are the empty set and
   singleton. All indices, including zero, have codes at level one. *)
let LH_NAT = new_recursive_definition num_RECURSION
 `(!k:num->A->bool. lh_nat k 0 = lh_code k {}) /\
  (!k:num->A->bool n. lh_nat k (SUC n) = lh_code k {lh_nat k n})`;;

let LH_NAT_STAGE = prove
 (`!k:num->A->bool i. oc_sizes k /\ 0 < i
     ==> !n. lh_nat k n IN lh_stage k i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[LH_NAT] THENL
   [ASM_MESON_TAC[LH_SMALL_PACK; LH_EMPTY_SMALL];
    ASM_MESON_TAC[LH_SINGLE_STAGE]]);;

let LH_NAT_VALID = prove
 (`!k:num->A->bool. oc_sizes k ==> !n. lh_valid k (lh_nat k n)`,
  MESON_TAC[LH_NAT_STAGE; LH_STAGE_VALID; LT_0]);;

let LH_NAT_ELTS = prove
 (`!k:num->A->bool. oc_sizes k
     ==> lh_elts k (lh_nat k 0) = {} /\
         (!n. lh_elts k (lh_nat k (SUC n)) = {lh_nat k n})`,
  SIMP_TAC[LH_NAT; LH_EMPTY_CODE; LH_SINGLE_CODE; LH_NAT_VALID]);;

let LH_NAT_EQ = prove
 (`!k:num->A->bool. oc_sizes k ==> !m n. lh_nat k m = lh_nat k n <=> m = n`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN X_GEN_TAC `j:num` THEN
  MP_TAC(SPEC `j:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `r:num` SUBST1_TAC)) THEN
  (EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `lh_elts (k:num->A->bool)`) THEN
    ASM_SIMP_TAC[LH_NAT_ELTS; NOT_INSERT_EMPTY; NOT_EMPTY_INSERT;
                 SET_RULE `{x:A} = {y} <=> x = y`; SUC_INJ];
    SIMP_TAC[]]));;

let LH_NATS_SMALL = prove
 (`!k:num->A->bool i. oc_sizes k /\ 0 < i
     ==> lh_small k i (IMAGE (lh_nat k) (:num))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_IMAGE_SMALL THEN
  ASM_SIMP_TAC[LH_NUM_LT; LH_NAT_STAGE]);;

let LH_NATS_PACK = prove
 (`!k:num->A->bool. oc_sizes k
     ==> lh_code k (IMAGE (lh_nat k) (:num)) IN lh_stage k 1 /\
         lh_elts k (lh_code k (IMAGE (lh_nat k) (:num))) =
         IMAGE (lh_nat k) (:num)`,
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_SMALL_PACK; LH_NATS_SMALL; ARITH_RULE `0 < 1`]);;

let LH_TUPLE = new_recursive_definition list_RECURSION
 `(!k:num->A->bool. lh_tuple k [] = lh_code k {}) /\
  (!k:num->A->bool x xs.
     lh_tuple k (CONS x xs) = lh_pair k x (lh_tuple k xs))`;;

let LH_TUPLE_STAGE = prove
 (`!k:num->A->bool i. oc_sizes k /\ 0 < i
     ==> !xs. ALL (\x. x IN lh_stage k i) xs ==> lh_tuple k xs IN lh_stage k i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; LH_TUPLE] THENL
   [ASM_MESON_TAC[LH_SMALL_PACK; LH_EMPTY_SMALL];
    ASM_SIMP_TAC[LH_PAIR_STAGE]]);;

let LH_TUPLE_VALID = prove
 (`!k:num->A->bool. oc_sizes k
     ==> !xs. ALL (lh_valid k) xs ==> lh_valid k (lh_tuple k xs)`,
  GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[ALL; LH_TUPLE; LH_EMPTY_CODE; LH_PAIR_ELTS]);;

let LH_TUPLE_EQ = prove
 (`!k:num->A->bool. oc_sizes k
     ==> !xs ys. ALL (lh_valid k) xs /\ ALL (lh_valid k) ys
                 ==> (lh_tuple k xs = lh_tuple k ys <=> xs = ys)`,
  GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN X_GEN_TAC `ys:A list` THEN
  MP_TAC(SPEC `ys:A list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `z:A` (X_CHOOSE_THEN `zs:A list` SUBST1_TAC))) THEN
  ASM_SIMP_TAC[ALL; LH_TUPLE; LH_PAIR_EQ; LH_TUPLE_VALID; CONS_11;
               NOT_CONS_NIL; LH_PAIR_NONEMPTY] THEN
  ASM_MESON_TAC[LH_PAIR_NONEMPTY; LH_TUPLE_VALID; NOT_CONS_NIL]);;

let LH_TUPLE_BELOW = prove
 (`!k:num->A->bool. oc_sizes k
     ==> !xs. ALL (lh_valid k) xs
              ==> !x. MEM x xs ==> TC (lh_mem k) x (lh_tuple k xs)`,
  GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; MEM; LH_TUPLE] THEN
  STRIP_TAC THEN X_GEN_TAC `x:A` THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC)
  THENL
   [ASM_SIMP_TAC[LH_PAIR_BELOW; LH_TUPLE_VALID];
    MATCH_MP_TAC TC_TRANS THEN EXISTS_TAC `lh_tuple (k:num->A->bool) t` THEN
    ASM_SIMP_TAC[LH_TUPLE_VALID; LH_PAIR_BELOW]]);;

(* Projections are specified on tuples of valid codes, at legal indices. *)
let LH_UNTUPLE = new_definition
 `lh_untuple (k:num->A->bool) a =
    @xs. ALL (lh_valid k) xs /\ lh_tuple k xs = a`;;

let LH_UNTUPLE_TUPLE = prove
 (`!k:num->A->bool xs. oc_sizes k /\ ALL (lh_valid k) xs
     ==> lh_untuple k (lh_tuple k xs) = xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_UNTUPLE] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[LH_TUPLE_EQ]);;

let LH_PROJ = new_definition
 `lh_proj (k:num->A->bool) a n = EL n (lh_untuple k a)`;;

let LH_PROJ_TUPLE = prove
 (`!k:num->A->bool xs n.
     oc_sizes k /\ ALL (lh_valid k) xs /\ n < LENGTH xs
     ==> lh_proj k (lh_tuple k xs) n = EL n xs /\
         TC (lh_mem k) (lh_proj k (lh_tuple k xs) n) (lh_tuple k xs)`,
  SIMP_TAC[LH_PROJ; LH_UNTUPLE_TUPLE; LH_TUPLE_BELOW; MEM_EL]);;

(* Bound lists even for a finite or empty alphabet. Enlarge the alphabet
   by a disjoint copy of the naturals before applying CARD_EQ_LIST_GEN. *)
let LH_LIST_BOUND = prove
 (`!k:num->A->bool i d.
     oc_sizes k /\ lh_small k i d ==> {xs | !x. MEM x xs ==> x IN d} <_c k i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < i` ASSUME_TAC THENL [ASM_MESON_TAC[LH_SMALL_POS]; ALL_TAC] THEN
  ABBREV_TAC `s = (d:A->bool) +_c (:num)` THEN
  TRANS_TAC CARD_LET_TRANS `{xs | !x. MEM x xs ==> x IN (s:(A+num)->bool)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_LE_LIST THEN EXPAND_TAC "s" THEN REWRITE_TAC[CARD_LE_ADDR];
    TRANS_TAC CARD_LET_TRANS `s:(A+num)->bool` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_EQ_IMP_LE THEN MATCH_MP_TAC CARD_EQ_LIST_GEN THEN
      EXPAND_TAC "s" THEN REWRITE_TAC[INFINITE_CARD_LE; CARD_LE_ADDL];
      EXPAND_TAC "s" THEN MATCH_MP_TAC CARD_ADD2_ABSORB_LT THEN
      ASM_SIMP_TAC[LH_SIZE_INFINITE; LH_NUM_LT] THEN ASM_MESON_TAC[LH_PACKABLE]]]);;

let LH_SEQUENCES = new_definition
 `lh_sequences (k:num->A->bool) d =
    IMAGE (lh_tuple k) {xs | !x. MEM x xs ==> x IN d}`;;

let LH_IN_SEQUENCES = prove
 (`!k:num->A->bool d a.
     a IN lh_sequences k d <=> ?xs. ALL (\x. x IN d) xs /\ a = lh_tuple k xs`,
  REWRITE_TAC[LH_SEQUENCES; IN_IMAGE; IN_ELIM_THM; GSYM ALL_MEM] THEN MESON_TAC[]);;

let LH_SEQUENCES_SMALL = prove
 (`!k:num->A->bool i d.
     oc_sizes k /\ lh_small k i d ==> lh_small k i (lh_sequences k d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_SEQUENCES] THEN
  MATCH_MP_TAC LH_IMAGE_SMALL THEN ASM_SIMP_TAC[LH_LIST_BOUND; IN_ELIM_THM] THEN
  MP_TAC(SPECL [`k:num->A->bool`; `i:num`] LH_TUPLE_STAGE) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[LH_SMALL_POS; LH_SMALL_IN]);;
