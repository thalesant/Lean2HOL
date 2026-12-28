(* Section 2.1.4. A HOL predicate is packable at i exactly when its
   elements lie in W_i and its cardinal is strictly below k i. *)

let LH_PACKABLE = new_definition
 `lh_small (k:num->A->bool) i s <=>
    s SUBSET lh_stage k i /\ s <_c k i`;;

let LH_SMALL_SUPPORT = prove
 (`!k:num->A->bool i s.
     oc_sizes k /\ lh_small k i s ==> s IN oc_small (k i)`,
  REWRITE_TAC[LH_PACKABLE; LH_SMALL] THEN
  MESON_TAC[LH_STAGE_BOUND; SUBSET_TRANS]);;

let LH_SMALL_PACK = prove
 (`!k:num->A->bool i s.
     oc_sizes k /\ lh_small k i s
     ==> lh_code k s IN lh_stage k i /\ lh_elts k (lh_code k s) = s`,
  MESON_TAC[LH_SMALL_SUPPORT; LH_PACK_SUPPORTED; LH_PACKABLE]);;

let LH_ELTS_SMALL = prove
 (`!k:num->A->bool i a.
     oc_sizes k /\ a IN lh_stage k i ==> lh_small k i (lh_elts k a)`,
  REWRITE_TAC[LH_PACKABLE] THEN MESON_TAC[LH_STAGE_INVERSION; LH_SMALL]);;

let LH_SMALL_POS = prove
 (`!k:num->A->bool i s. oc_sizes k /\ lh_small k i s ==> 0 < i`,
  MESON_TAC[LH_SMALL_SUPPORT; LH_SUPPORT_POS; LT_0]);;

let LH_SMALL_IN = prove
 (`!k:num->A->bool i s x. lh_small k i s /\ x IN s ==> x IN lh_stage k i`,
  SIMP_TAC[LH_PACKABLE; SUBSET] THEN MESON_TAC[]);;

let LH_NUM_LT = prove
 (`!k:num->A->bool i. oc_sizes k /\ 0 < i ==> (:num) <_c k i`,
  REWRITE_TAC[OC_SIZES] THEN MESON_TAC[num_CASES; LT_REFL]);;

let LH_FINITE_SMALL = prove
 (`!k:num->A->bool i s.
     oc_sizes k /\ 0 < i /\ FINITE s /\ s SUBSET lh_stage k i
     ==> lh_small k i s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_PACKABLE] THEN
  TRANS_TAC CARD_LT_TRANS `(:num)` THEN ASM_SIMP_TAC[GSYM FINITE_CARD_LT; LH_NUM_LT]);;

let LH_EMPTY_SMALL = prove
 (`!k:num->A->bool i. oc_sizes k /\ 0 < i ==> lh_small k i {}`,
  SIMP_TAC[LH_FINITE_SMALL; FINITE_EMPTY; EMPTY_SUBSET]);;

let LH_SUBSET_SMALL = prove
 (`!k:num->A->bool i s t.
     lh_small k i s /\ t SUBSET s ==> lh_small k i t`,
  REWRITE_TAC[LH_PACKABLE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SUBSET_TRANS]; ALL_TAC] THEN
  TRANS_TAC CARD_LET_TRANS `s:A->bool` THEN ASM_SIMP_TAC[CARD_LE_SUBSET]);;

let LH_IMAGE_SMALL = prove
 (`!k:num->A->bool i d (f:B->A).
     d <_c k i /\ (!x. x IN d ==> f x IN lh_stage k i)
     ==> lh_small k i (IMAGE f d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_PACKABLE; SUBSET; FORALL_IN_IMAGE] THEN
  TRANS_TAC CARD_LET_TRANS `d:B->bool` THEN ASM_REWRITE_TAC[CARD_LE_IMAGE]);;

let LH_MAP_SMALL = prove
 (`!k:num->A->bool i d (f:A->A).
     lh_small k i d /\ (!x. x IN d ==> f x IN lh_stage k i)
     ==> lh_small k i (IMAGE f d)`,
  MESON_TAC[LH_IMAGE_SMALL; LH_PACKABLE]);;

(* Isolate the two higher-order clauses of the size condition. *)
let LH_SIZES_CLOSURE = prove
 (`!k:num->A->bool i d.
     oc_sizes k /\ d IN oc_small (k i)
     ==> {t | t SUBSET d} <_c k i /\
         (!f:A->A->bool. (!x. x IN d ==> f x IN oc_small (k i))
                         ==> UNIONS (IMAGE f d) <_c k i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC o MATCH_MP LH_SUPPORT_POS) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[OC_SIZES; LH_SMALL] THEN MESON_TAC[]);;

let LH_UNIONS_SMALL = prove
 (`!k:num->A->bool i d f.
     oc_sizes k /\ lh_small k i d /\ (!x. x IN d ==> lh_small k i (f x))
     ==> lh_small k i (UNIONS (IMAGE f d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_PACKABLE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[LH_PACKABLE];
    MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `d:A->bool`] LH_SIZES_CLOSURE) THEN
    ASM_MESON_TAC[LH_SMALL_SUPPORT]]);;

let LH_UNION_MEMBERS_SMALL = prove
 (`!k:num->A->bool i a.
     oc_sizes k /\ a IN lh_stage k i
     ==> lh_small k i (UNIONS (IMAGE (lh_elts k) (lh_elts k a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_UNIONS_SMALL THEN
  ASM_SIMP_TAC[LH_ELTS_SMALL; LH_IN_ELTS] THEN
  ASM_MESON_TAC[LH_STAGE_TRANS; LH_ELTS_SMALL]);;

let LH_POWER = new_definition
 `lh_power (k:num->A->bool) s = IMAGE (lh_code k) {t | t SUBSET s}`;;

let LH_IN_POWER = prove
 (`!k:num->A->bool s a.
     a IN lh_power k s <=> ?t. t SUBSET s /\ a = lh_code k t`,
  REWRITE_TAC[LH_POWER; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

let LH_POWER_SMALL = prove
 (`!k:num->A->bool i s.
     oc_sizes k /\ lh_small k i s ==> lh_small k i (lh_power k s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_POWER] THEN
  MATCH_MP_TAC LH_IMAGE_SMALL THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_MESON_TAC[LH_SIZES_CLOSURE; LH_SMALL_SUPPORT; LH_SMALL_PACK; LH_SUBSET_SMALL]);;

let LH_POWER_ELTS = prove
 (`!k:num->A->bool i s a.
     oc_sizes k /\ lh_small k i s
     ==> (a IN lh_power k s <=> a IN lh_stage k i /\ lh_elts k a SUBSET s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_IN_POWER] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `t:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_MESON_TAC[LH_SMALL_PACK; LH_SUBSET_SMALL];
    STRIP_TAC THEN EXISTS_TAC `lh_elts (k:num->A->bool) a` THEN
    ASM_MESON_TAC[LH_STAGE_INVERSION]]);;

let LH_SMALL_LIFT = prove
 (`!k:num->A->bool i j s.
     oc_sizes k /\ i <= j /\ lh_small k i s ==> lh_small k j s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_code (k:num->A->bool) s IN lh_stage k j` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_SMALL_PACK; LH_STAGE_MONOTONE; SUBSET];
    ASM_MESON_TAC[LH_ELTS_SMALL; LH_SMALL_PACK]]);;

let LH_SIZE_INFINITE = prove
 (`!k:num->A->bool i. oc_sizes k /\ 0 < i ==> INFINITE (k i)`,
  SIMP_TAC[INFINITE_CARD_LE; CARD_LT_IMP_LE; LH_NUM_LT]);;

let LH_UNION_SMALL = prove
 (`!k:num->A->bool i s t.
     oc_sizes k /\ lh_small k i s /\ lh_small k i t ==> lh_small k i (s UNION t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `INFINITE ((k:num->A->bool) i)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_SIZE_INFINITE; LH_SMALL_POS]; ALL_TAC] THEN
  REWRITE_TAC[LH_PACKABLE; UNION_SUBSET] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_PACKABLE]; ALL_TAC] THEN
  TRANS_TAC CARD_LET_TRANS `(s:A->bool) +_c (t:A->bool)` THEN
  REWRITE_TAC[UNION_LE_ADD_C] THEN MATCH_MP_TAC CARD_ADD2_ABSORB_LT THEN
  ASM_MESON_TAC[LH_PACKABLE]);;
