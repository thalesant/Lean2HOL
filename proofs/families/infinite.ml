(* One fiber. Rule 0 asks for every positive numeral. Rule 1 is
   nullary and rule n+2 asks for n+1. The witness of rule 0 therefore
   has a child of each finite height. *)
let LH_STAIRS = new_definition
 `lh_stairs (k:num->A->bool) =
    lh_rules (:num) (\w. 0,lh_nat k w)
      (\w. if w = 0 then IMAGE (lh_nat k o SUC) (:num)
           else if w = SUC 0 then {} else {lh_nat k (PRE w)})
      (\w p. 0,p)`;;

let LH_STAIR_ROWS = prove
 (`!k:num->A->bool.
    (!w. lh_enabled (lh_stairs k) w) /\
    (!w. lh_out (lh_stairs k) w = (0,lh_nat k w)) /\
    (!w p. lh_input_at (lh_stairs k) w p = (0,p)) /\
    lh_positions (lh_stairs k) 0 = IMAGE (lh_nat k o SUC) (:num) /\
    lh_positions (lh_stairs k) (SUC 0) = {} /\
    (!n. lh_positions (lh_stairs k) (SUC (SUC n)) = {lh_nat k (SUC n)})`,
  REWRITE_TAC[LH_STAIRS; LH_ENABLED; LH_OUT; LH_INPUT_AT; LH_POSITIONS;
              REWRITE_RULE[IN] IN_UNIV; NOT_SUC; SUC_INJ; PRE]);;

let LH_STAIR_LABELLED = prove
 (`!k:num->A->bool. oc_sizes k ==>
     lh_labelled (lh_stairs k) (lh_nat k)
       (IMAGE (lh_nat k) (:num)) (IMAGE (lh_nat k) (:num))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_LABELLED] THEN
  ASM_SIMP_TAC[LH_NAT_EQ; LH_STAIR_ROWS] THEN
  GEN_TAC THEN REWRITE_TAC[LH_STAIRS; LH_POSITIONS] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN TRY COND_CASES_TAC THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; IN_UNIV; IN_SING; NOT_IN_EMPTY; o_THM] THEN MESON_TAC[]);;

let LH_STAIR_SEED = prove
 (`!k:num->A->bool n. (0,lh_nat k (SUC n)) IN lh_generated (lh_stairs k)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [MP_TAC(ISPECL [`lh_stairs (k:num->A->bool)`;`SUC 0`] LH_GENERATED_INTRO);
    MP_TAC(ISPECL [`lh_stairs (k:num->A->bool)`;`SUC(SUC n)`] LH_GENERATED_INTRO)] THEN
  REWRITE_TAC[LH_APPLICABLE; LH_STAIR_ROWS; IN_SING; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]);;

let LH_STAIR_ROOT = prove
 (`!k:num->A->bool. oc_sizes k ==>
     (0,lh_nat k 0) IN lh_generated (lh_stairs k) /\
     INFINITE (lh_positions (lh_stairs k) 0)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`lh_stairs (k:num->A->bool)`;`0`] LH_GENERATED_INTRO) THEN
    REWRITE_TAC[LH_APPLICABLE; LH_STAIR_ROWS; FORALL_IN_IMAGE; o_THM; LH_STAIR_SEED];
    REWRITE_TAC[LH_STAIR_ROWS] THEN MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] INFINITE_IMAGE_INJ) THEN
    ASM_SIMP_TAC[o_THM; LH_NAT_EQ; SUC_INJ; num_INFINITE]]);;

let LH_STAIR_SMALL = prove
 (`!k:num->A->bool h. oc_sizes k /\ 0 < h ==>
     lh_small k h (lh_fiber (lh_stairs k) 0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_TREE_BOUND THEN
  MAP_EVERY EXISTS_TAC [`lh_nat (k:num->A->bool)`; `IMAGE (lh_nat (k:num->A->bool)) (:num)`;
                        `IMAGE (lh_nat (k:num->A->bool)) (:num)`] THEN
  ASM_SIMP_TAC[LH_STAIR_LABELLED; LH_NATS_SMALL; LH_STAGE_CLOSED; LH_STAIR_ROWS;
               LH_NAT_STAGE]);;

let LH_STAIR_TREE = new_definition
 `lh_stair_tree (k:num->A->bool) w t <=>
    ((0,lh_nat k w),t) IN lh_witness (lh_stairs k) (lh_nat k)
       (IMAGE (lh_nat k) (:num)) (IMAGE (lh_nat k) (:num))`;;

let LH_STAIR_CASES = prove
 (`!k:num->A->bool j t.
     oc_sizes k /\ lh_stair_tree k j t
     ==> ([],lh_nat k j) IN t /\
         (!i. lh_nat k i IN lh_positions (lh_stairs k) j ==>
           ?u. lh_stair_tree k i u /\
               (!xs y. (xs,y) IN u ==> (CONS (lh_nat k i) xs,y) IN t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_STAIR_TREE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o MATCH_MP LH_WITNESS_CASES)) THEN
  ASM_SIMP_TAC[LH_STAIR_ROWS; PAIR_EQ; LH_NAT_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `a:A->A list#A->bool` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[LH_GRAFT_CLAUSES] THEN GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `(a:A->A list#A->bool) (lh_nat k i)` THEN ASM_SIMP_TAC[]);;

let LH_STAIR_HEIGHT = prove
 (`!k:num->A->bool. oc_sizes k ==> !n t. lh_stair_tree k (SUC n) t
     ==> ?xs y. LENGTH xs = n /\ (xs,y) IN t`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP LH_STAIR_CASES
    (CONJ (ASSUME `oc_sizes (k:num->A->bool)`) th))) THENL
   [MESON_TAC[LENGTH];
    DISCH_THEN(MP_TAC o SPEC `SUC n` o CONJUNCT2) THEN
    REWRITE_TAC[LH_STAIR_ROWS; IN_SING] THEN ASM_MESON_TAC[LENGTH]]);;

let LH_UNBOUNDED_TREE = prove
 (`!k:num->A->bool. oc_sizes k ==>
     ?t. lh_stair_tree k 0 t /\ (!n. ?xs y. LENGTH xs = n /\ (xs,y) IN t)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?t. lh_stair_tree (k:num->A->bool) 0 t` MP_TAC THENL
   [REWRITE_TAC[LH_STAIR_TREE] THEN MATCH_MP_TAC LH_WITNESS_EXISTS THEN
    ASM_SIMP_TAC[LH_STAIR_LABELLED; LH_STAIR_ROOT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:A list#A->bool`) THEN EXISTS_TAC `t:A list#A->bool` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n. lh_nat (k:num->A->bool) (SUC n) IN lh_positions (lh_stairs k) 0`
    ASSUME_TAC THENL
   [REWRITE_TAC[LH_STAIR_ROWS; IN_IMAGE; IN_UNIV; o_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_MESON_TAC[LH_STAIR_CASES; LENGTH];
    MP_TAC(ISPECL [`k:num->A->bool`;`0`;`t:A list#A->bool`] LH_STAIR_CASES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `SUC n` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_STAIR_HEIGHT; LENGTH]]);;
