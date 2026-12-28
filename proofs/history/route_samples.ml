(* A completed observation is exactly a sample of the compact input
   telescope, with the same index values. There may be no samples. *)
let LH_ROUTE_SAMPLE = prove
 (`!ds k:num->A->bool v d h ts b xs cs j js.
    oc_sizes k /\ lh_bounded k v h d ds /\
    lh_input_route k v d ds ts b xs cs j js
    ==> ALL (lh_valid k) xs /\ lh_tuple k xs IN lh_samples k v d ds /\
        j = b /\ js = MAP (v (lh_extend_tuple k d (lh_tuple k xs))) ts`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_INPUT_ROUTE; LH_BOUNDED] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[LH_EXTEND_NIL; LH_SAMPLES; ALL; IN_SING]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;
    `lh_push (x:A) d`;`h':num`;`ts:lh_term list`;`b:num`;`ys:A list`;`es:A list`;
    `j:num`;`js:A list`]) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) x` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_VISIBLE; LH_ELEMENT_VALID]; ALL_TAC] THEN
  ASM_SIMP_TAC[ALL; LH_EXTEND_TUPLE_CONS] THEN
  REWRITE_TAC[LH_TUPLE; LH_SAMPLES; LH_IN_SIGMA] THEN ASM_MESON_TAC[]);;

let LH_SAMPLE_ROUTE = prove
 (`!ds k:num->A->bool v d h ts b y.
    oc_sizes k /\ lh_bounded k v h d ds /\ y IN lh_samples k v d ds
    ==> ?xs cs. y = lh_tuple k xs /\ ALL (lh_valid k) xs /\
          lh_input_route k v d ds ts b xs cs b (MAP (v (lh_extend_tuple k d y)) ts)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_BOUNDED; LH_SAMPLES; IN_SING; LH_IN_SIGMA] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`[]:A list`;`[]:A list`] THEN
    ASM_SIMP_TAC[LH_INPUT_ROUTE; LH_EXTEND_NIL; ALL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;
    `lh_push (x:A) d`;`h':num`;`ts:lh_term list`;`b:num`;`y':A`]) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) x` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_VISIBLE; LH_ELEMENT_VALID]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`CONS (x:A) xs`;`CONS ((v:(num->A)->lh_term->A) d h) cs`] THEN
  SUBGOAL_THEN `lh_extend_tuple (k:num->A->bool) d y = lh_extend_tuple k (lh_push x d) y'`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`d:num->A`;`x:A`;`xs:A list`] LH_EXTEND_TUPLE_CONS) THEN
    ASM_REWRITE_TAC[LH_TUPLE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ALL; LH_TUPLE; LH_INPUT_ROUTE; CONS_11] THEN ASM_MESON_TAC[]);;
