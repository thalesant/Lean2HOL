(* Nonempty paths in the membership relation. *)
let LH_TC_WF = prove
 (`!k:num->A->bool. oc_sizes k ==> WF (TC (lh_mem k))`,
  REWRITE_TAC[WF_TC; LH_MEM_WF]);;

let LH_TC_STAGE = prove
 (`!k:num->A->bool i x y.
     oc_sizes k /\ TC (lh_mem k) x y /\ y IN lh_stage k i
     ==> x IN lh_stage k i`,
  GEN_TAC THEN GEN_TAC THEN
  MP_TAC(SPECL [`lh_mem (k:num->A->bool)`;
                `\x y:A. oc_sizes k /\ y IN lh_stage k i ==> x IN lh_stage k i`]
               TC_INDUCT) THEN BETA_TAC THEN MESON_TAC[LH_STAGE_TRANS]);;

let LH_STAGE_VALID = prove
 (`!k:num->A->bool i x. x IN lh_stage k i ==> lh_valid k x`,
  MESON_TAC[LH_VALID]);;

let LH_STAGE_POS = prove
 (`!k:num->A->bool i x. oc_sizes k /\ x IN lh_stage k i ==> 0 < i`,
  MESON_TAC[LH_ELTS_SMALL; LH_SMALL_POS]);;

let LH_COMMON_STAGE = prove
 (`!k:num->A->bool x y.
     oc_sizes k /\ lh_valid k x /\ lh_valid k y
     ==> ?i. x IN lh_stage k i /\ y IN lh_stage k i`,
  REWRITE_TAC[LH_VALID] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_TAC `i:num`) (X_CHOOSE_TAC `j:num`))) THEN
  EXISTS_TAC `i+j:num` THEN
  ASM_MESON_TAC[LH_STAGE_MONOTONE; SUBSET; LE_ADD; ARITH_RULE `j <= i+j`]);;

let LH_EMPTY_CODE = prove
 (`!k:num->A->bool. oc_sizes k
     ==> lh_valid k (lh_code k {}) /\ lh_elts k (lh_code k {}) = {}`,
  REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[LH_EMPTY_SMALL; LH_SMALL_PACK; LH_STAGE_VALID; LT_0]);;

let LH_DOUBLE_STAGE = prove
 (`!k:num->A->bool i x y.
     oc_sizes k /\ x IN lh_stage k i /\ y IN lh_stage k i
     ==> lh_code k {x,y} IN lh_stage k i /\ lh_elts k (lh_code k {x,y}) = {x,y}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_small (k:num->A->bool) i {x,y}` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_FINITE_SMALL THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET] THEN
    ASM_MESON_TAC[LH_STAGE_POS];
    ASM_MESON_TAC[LH_SMALL_PACK]]);;

let LH_DOUBLE_CODE = prove
 (`!k:num->A->bool x y.
     oc_sizes k /\ lh_valid k x /\ lh_valid k y
     ==> lh_valid k (lh_code k {x,y}) /\ lh_elts k (lh_code k {x,y}) = {x,y}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_MESON_TAC[LH_COMMON_STAGE; LH_DOUBLE_STAGE; LH_STAGE_VALID]);;

let LH_SINGLE_STAGE = prove
 (`!k:num->A->bool i x.
     oc_sizes k /\ x IN lh_stage k i ==> lh_code k {x} IN lh_stage k i`,
  MESON_TAC[LH_DOUBLE_STAGE; INSERT_INSERT]);;

let LH_SINGLE_CODE = prove
 (`!k:num->A->bool x.
     oc_sizes k /\ lh_valid k x
     ==> lh_valid k (lh_code k {x}) /\ lh_elts k (lh_code k {x}) = {x}`,
  MESON_TAC[LH_DOUBLE_CODE; INSERT_INSERT]);;

(* Decode twice before comparing the Kuratowski sets. *)
let LH_PAIR = new_definition
 `lh_pair (k:num->A->bool) x y = lh_code k {lh_code k {x},lh_code k {x,y}}`;;

let LH_PAIR_STAGE = prove
 (`!k:num->A->bool i x y.
     oc_sizes k /\ x IN lh_stage k i /\ y IN lh_stage k i
     ==> lh_pair k x y IN lh_stage k i`,
  SIMP_TAC[LH_PAIR; LH_DOUBLE_STAGE; LH_SINGLE_STAGE]);;

let LH_PAIR_ELTS = prove
 (`!k:num->A->bool x y.
     oc_sizes k /\ lh_valid k x /\ lh_valid k y
     ==> lh_valid k (lh_pair k x y) /\
         lh_elts k (lh_pair k x y) = {lh_code k {x},lh_code k {x,y}}`,
  SIMP_TAC[LH_PAIR; LH_DOUBLE_CODE; LH_SINGLE_CODE]);;

let LH_PAIR_EQ = prove
 (`!k:num->A->bool x y u v.
     oc_sizes k /\ lh_valid k x /\ lh_valid k y /\ lh_valid k u /\ lh_valid k v
     ==> (lh_pair k x y = lh_pair k u v <=> x = u /\ y = v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `\a:A. IMAGE (lh_elts k) (lh_elts k a)`) THEN
    ASM_SIMP_TAC[LH_PAIR_ELTS; IMAGE_CLAUSES; LH_SINGLE_CODE; LH_DOUBLE_CODE] THEN
    REWRITE_TAC[SET_RULE `{a:A,b} = {c,d} <=> a=c /\ b=d \/ a=d /\ b=c`] THEN
    SET_TAC[];
    SIMP_TAC[]]);;

let LH_PAIR_NONEMPTY = prove
 (`!k:num->A->bool x y.
     oc_sizes k /\ lh_valid k x /\ lh_valid k y
     ==> ~(lh_pair k x y = lh_code k {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `lh_elts (k:num->A->bool)`) THEN
  ASM_SIMP_TAC[LH_PAIR_ELTS; LH_EMPTY_CODE; NOT_INSERT_EMPTY]);;

let LH_PAIR_BELOW = prove
 (`!k:num->A->bool x y.
     oc_sizes k /\ lh_valid k x /\ lh_valid k y
     ==> TC (lh_mem k) x (lh_pair k x y) /\ TC (lh_mem k) y (lh_pair k x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC TC_TRANS_R THEN EXISTS_TAC `lh_code (k:num->A->bool) {x,y}` THEN
  (CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC TC_INC]) THEN
  ASM_SIMP_TAC[GSYM LH_IN_ELTS; LH_PAIR_ELTS; LH_DOUBLE_CODE; IN_INSERT]);;

(* Predicates of coded pairs. The fibers may depend on the first entry. *)
let LH_SIGMA = new_definition
 `lh_sigma (k:num->A->bool) d b =
    UNIONS (IMAGE (\x. IMAGE (lh_pair k x) (b x)) d)`;;

let LH_IN_SIGMA = prove
 (`!k:num->A->bool d b p.
     p IN lh_sigma k d b <=> ?x y. x IN d /\ y IN b x /\ p = lh_pair k x y`,
  REWRITE_TAC[LH_SIGMA; UNIONS_IMAGE; IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[]);;

let LH_SIGMA_SMALL = prove
 (`!k:num->A->bool i d b.
     oc_sizes k /\ lh_small k i d /\ (!x. x IN d ==> lh_small k i (b x))
     ==> lh_small k i (lh_sigma k d b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_SIGMA] THEN
  MATCH_MP_TAC LH_UNIONS_SMALL THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_MAP_SMALL THEN
  ASM_MESON_TAC[LH_PAIR_STAGE; LH_SMALL_IN]);;

let LH_PRODUCT = new_definition
 `lh_product (k:num->A->bool) d s = lh_sigma k d (\x. s)`;;

let LH_IN_PRODUCT = prove
 (`!k:num->A->bool d s p.
     p IN lh_product k d s <=> ?x y. x IN d /\ y IN s /\ p = lh_pair k x y`,
  REWRITE_TAC[LH_PRODUCT; LH_IN_SIGMA]);;

let LH_PRODUCT_SMALL = prove
 (`!k:num->A->bool i d s.
     oc_sizes k /\ lh_small k i d /\ lh_small k i s
     ==> lh_small k i (lh_product k d s)`,
  SIMP_TAC[LH_PRODUCT; LH_SIGMA_SMALL]);;
