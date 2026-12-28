(* Section 2.1.4. Keep cardinality and containment as separate obligations.
   In particular an arbitrary HOL function need not have a bounded image. *)

let LH_PACK = prove
 (`!k:num->A->bool i s.
     oc_sizes k /\ s SUBSET lh_stage k i /\ s <_c k i
     ==> lh_code k s IN lh_stage k i /\ (!x. lh_mem k x (lh_code k s) <=> x IN s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`k:num->A->bool`; `i:num`; `s:A->bool`] LH_PACK_SUPPORTED) THEN
  REWRITE_TAC[LH_SMALL; EXTENSION; LH_IN_ELTS] THEN
  ASM_MESON_TAC[SUBSET_TRANS; LH_STAGE_BOUND]);;

let LH_PACK_IFF = prove
 (`!k:num->A->bool. oc_sizes k ==> !i s.
     (s SUBSET lh_stage k i /\ s <_c k i <=>
      ?y. y IN lh_stage k i /\ lh_elts k y = s)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `lh_code (k:num->A->bool) s` THEN
    REWRITE_TAC[EXTENSION; LH_IN_ELTS] THEN ASM_MESON_TAC[LH_PACK];
    DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM))) THEN
    ASM_MESON_TAC[LH_STAGE_INVERSION; LH_SMALL]]);;

(* Values from different stages which pack the same predicate coincide. *)
let LH_PACK_UNIQUE = prove
 (`!k:num->A->bool i j x y s.
     oc_sizes k /\ x IN lh_stage k i /\ y IN lh_stage k j /\
     lh_elts k x = s /\ lh_elts k y = s
     ==> x = lh_code k s /\ y = lh_code k s /\ x = y`,
  MESON_TAC[LH_STAGE_INVERSION]);;

let LH_UNIVERSE = new_definition
 `lh_universe (k:num->A->bool) i = lh_code k (lh_stage k i)`;;

let LH_UNIVERSE_MEMBERS = prove
 (`!k:num->A->bool. oc_sizes k ==> !i.
     lh_universe k i IN lh_stage k (SUC i) /\
     (!x. lh_mem k x (lh_universe k i) <=> x IN lh_stage k i)`,
  GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[LH_UNIVERSE] THEN MATCH_MP_TAC LH_PACK THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_STAGE_MONOTONE; ARITH_RULE `i <= SUC i`];
    TRANS_TAC CARD_LET_TRANS `(k:num->A->bool) i` THEN
    ASM_SIMP_TAC[CARD_LE_SUBSET; LH_STAGE_BOUND; LH_SIZES_LT]]);;

let LH_UNIVERSE_CHAIN = prove
 (`!k:num->A->bool. oc_sizes k ==> !i.
     lh_mem k (lh_universe k i) (lh_universe k (SUC i))`,
  MESON_TAC[LH_UNIVERSE_MEMBERS]);;

let LH_BOUNDED_IMAGE = prove
 (`!k:num->A->bool i d (f:B->A).
     oc_sizes k /\ d <_c k i /\ (!x. x IN d ==> f x IN lh_stage k i)
     ==> lh_code k (IMAGE f d) IN lh_stage k i /\
         (!y. lh_mem k y (lh_code k (IMAGE f d)) <=> y IN IMAGE f d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_PACK THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  TRANS_TAC CARD_LET_TRANS `d:B->bool` THEN ASM_REWRITE_TAC[CARD_LE_IMAGE]);;

let LH_REPLACEMENT = prove
 (`!k:num->A->bool i a (f:A->A).
     oc_sizes k /\ a IN lh_stage k i /\
     (!x. lh_mem k x a ==> f x IN lh_stage k i)
     ==> lh_code k (IMAGE f (lh_elts k a)) IN lh_stage k i /\
         (!y. lh_mem k y (lh_code k (IMAGE f (lh_elts k a))) <=>
              ?x. lh_mem k x a /\ y = f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`k:num->A->bool`; `i:num`; `lh_elts (k:num->A->bool) a`;
                  `f:A->A`] LH_BOUNDED_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LH_IN_ELTS] THEN ASM_MESON_TAC[LH_STAGE_INVERSION; LH_SMALL];
    REWRITE_TAC[IN_IMAGE; LH_IN_ELTS] THEN MESON_TAC[]]);;
