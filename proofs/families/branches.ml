(* Dependent application over complete compact input tuples.
   B can vary with the entire input.  Each suffix has its own product. *)

let LH_CURRY_INPUTS = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d f:A->A.
      lh_curry_inputs k v d [] f = f (lh_tuple k [])) /\
  (!k v d a es f. lh_curry_inputs k v d (CONS a es) f =
     lh_lam k (v d a)
       (\x. lh_curry_inputs k v (lh_push x d) es (f o lh_pair k x)))`;;

let LH_READ_INPUTS = new_recursive_definition list_RECURSION
 `(!k:num->A->bool z:A t:A. lh_read_inputs k ([]:lh_term list) z t = z) /\
  (!k a es z t. lh_read_inputs k (CONS a es) z t =
     lh_read_inputs k es (lh_app k z (FST (lh_unpair k t))) (SND (lh_unpair k t)))`;;

let LH_INPUT_PRODUCT = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d b:A->A.
      lh_input_product k v d [] b = b (lh_tuple k [])) /\
  (!k v d a es b. lh_input_product k v d (CONS a es) b =
     lh_pi k (v d a)
       (\x. lh_input_product k v (lh_push x d) es (b o lh_pair k x)))`;;

let LH_INPUT_TYPES = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d b:A->A.
      lh_input_types k v d [] b <=> T) /\
  (!k v d a es b. lh_input_types k v d (CONS a es) b <=>
     (?i j. lh_typed k i j (v d a)
        (\x. lh_input_product k v (lh_push x d) es (b o lh_pair k x))) /\
     (!x. x IN lh_el k (v d a)
          ==> lh_input_types k v (lh_push x d) es (b o lh_pair k x)))`;;

let LH_CURRY_CONG = prove
 (`!es k:num->A->bool v d f g.
     (!t. t IN lh_samples k v d es ==> f t = g t)
     ==> lh_curry_inputs k v d es f = lh_curry_inputs k v d es g`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_CURRY_INPUTS; LH_SAMPLES; IN_SING; LH_IN_SIGMA] THEN
  REPEAT STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LH_LAM_CONG THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[]);;

let LH_CURRY_STAGE = prove
 (`!es k:num->A->bool v i d f.
     oc_sizes k /\ 0 < i /\ lh_bounded k v i d es /\
     (!t. t IN lh_samples k v d es ==> f t IN lh_stage k i)
     ==> lh_curry_inputs k v d es f IN lh_stage k i`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_CURRY_INPUTS; LH_BOUNDED; LH_SAMPLES; IN_SING; LH_IN_SIGMA] THEN
  REPEAT STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_LAM] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[LH_BASIC_STAGE] THEN
  MATCH_MP_TAC LH_FN_STAGE THEN ASM_SIMP_TAC[LH_VISIBLE_SIZE] THEN
  MATCH_MP_TAC LH_GRAPH_STAGE THEN ASM_SIMP_TAC[LH_VISIBLE_SIZE] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[o_THM] THEN ASM_MESON_TAC[]);;

let LH_ELEMENT_VALID = prove
 (`!k:num->A->bool i a x.
    oc_sizes k /\ a IN lh_class k i /\ x IN lh_el k a ==> lh_valid k x`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `lh_visible (k:num->A->bool) (SUC i) a` ASSUME_TAC
  THENL [REWRITE_TAC[LH_VISIBLE] THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
         ASM_MESON_TAC[LH_VISIBLE_SIZE; LT_0; LH_STAGE_VALID; LH_SMALL_IN]]);;

let LH_PAIR_VALID = prove
 (`!k:num->A->bool x y. oc_sizes k /\ lh_valid k x /\ lh_valid k y
     ==> lh_valid k (lh_pair k x y)`,
  REWRITE_TAC[LH_VALID] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `MAX i i'` THEN
  MATCH_MP_TAC LH_PAIR_STAGE THEN
  ASM_MESON_TAC[LH_STAGE_MONOTONE; SUBSET; ARITH_RULE `i <= MAX i j /\ j <= MAX i j`]);;

let LH_SAMPLE_VALID = prove
 (`!es k:num->A->bool v d b t.
     oc_sizes k /\ lh_input_types k v d es b /\ t IN lh_samples k v d es
     ==> lh_valid k t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_INPUT_TYPES; LH_SAMPLES; IN_SING;
    LH_IN_SIGMA; LH_TYPED] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[LH_TUPLE_VALID; ALL];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_PAIR_VALID THEN
    ASM_MESON_TAC[LH_ELEMENT_VALID]]);;

let LH_INPUT_FORM = prove
 (`!es k:num->A->bool v i d b j.
     oc_sizes k /\ lh_bounded k v i d es /\ (j = 0 \/ i <= j) /\
     (!t. t IN lh_samples k v d es ==> b t IN lh_class k j)
     ==> lh_input_types k v d es b /\ lh_input_product k v d es b IN lh_class k j`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_INPUT_TYPES; LH_INPUT_PRODUCT; LH_BOUNDED; LH_SAMPLES; IN_SING;
              LH_IN_SIGMA; LH_VISIBLE] THENL [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC)
      ASSUME_TAC) (CONJUNCTS_THEN ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!x:A. x IN lh_el k (v d h) ==>
      lh_input_types k v (lh_push x d) t (b o lh_pair k x) /\
      lh_input_product k v (lh_push x d) t (b o lh_pair k x) IN lh_class k j`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
     [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`i:num`;`lh_push (x:A) d`;
      `(b:A->A) o lh_pair k x`;`j:num`]) THEN ASM_SIMP_TAC[o_THM] THEN
    ASM_MESON_TAC[];
    SUBGOAL_THEN
     `lh_typed (k:num->A->bool) l j (v d h)
       (\x. lh_input_product k v (lh_push x d) t (b o lh_pair k x))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LH_TYPED]; ALL_TAC] THEN
    SUBGOAL_THEN `lh_imax l j = j` ASSUME_TAC THENL
     [REWRITE_TAC[LH_IMAX] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[LH_PI_FORM]]]);;

let LH_INPUT_VALID = prove
 (`!k:num->A->bool v d h t b x y i j.
     oc_sizes k /\
     lh_typed k i j (v d h)
       (\x. lh_input_product k v (lh_push x d) t (b o lh_pair k x)) /\
     lh_input_types k v (lh_push x d) t (b o lh_pair k x) /\
     x IN lh_el k (v d h) /\ y IN lh_samples k v (lh_push x d) t
     ==> lh_unpair k (lh_pair k x y) = (x,y)`,
  REWRITE_TAC[LH_TYPED] THEN MESON_TAC[LH_UNPAIR_PAIR; LH_ELEMENT_VALID; LH_SAMPLE_VALID]);;

let LH_INPUT_BETA = prove
 (`!es k:num->A->bool v d b f.
     oc_sizes k /\ lh_input_types k v d es b /\
     (!t. t IN lh_samples k v d es ==> f t IN lh_el k (b t))
     ==> lh_curry_inputs k v d es f IN lh_el k (lh_input_product k v d es b) /\
         (!t. t IN lh_samples k v d es ==>
             lh_read_inputs k es (lh_curry_inputs k v d es f) t = f t)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_INPUT_TYPES; LH_INPUT_PRODUCT;
    LH_CURRY_INPUTS; LH_READ_INPUTS; LH_SAMPLES; LH_IN_SIGMA; IN_SING] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `!x:A. x IN lh_el k (v d h) ==>
       lh_curry_inputs k v (lh_push x d) t (f o lh_pair k x) IN
         lh_el k (lh_input_product k v (lh_push x d) t (b o lh_pair k x)) /\
       (!y. y IN lh_samples k v (lh_push x d) t ==>
          lh_read_inputs k t (lh_curry_inputs k v (lh_push x d) t (f o lh_pair k x)) y =
          f (lh_pair k x y))` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
     [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`lh_push (x:A) d`;
      `(b:A->A) o lh_pair k x`;`(f:A->A) o lh_pair k x`]) THEN
    ASM_SIMP_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `lh_section (k:num->A->bool) (v d h)
       (\x. lh_input_product k v (lh_push x d) t (b o lh_pair k x))
       (\x. lh_curry_inputs k v (lh_push x d) t (f o lh_pair k x))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LH_SECTION]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_LAM_IN]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lh_unpair k (lh_pair k (x:A) y) = (x,y)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_INPUT_VALID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `i:num`; `j:num`; `(v:(num->A)->lh_term->A) d h`;
    `\x:A. lh_input_product k v (lh_push x d) t (b o lh_pair k x)`;
    `\x:A. lh_curry_inputs k v (lh_push x d) t (f o lh_pair k x)`] LH_BETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

let LH_INPUT_ETA = prove
 (`!es k:num->A->bool v d b z.
     oc_sizes k /\ lh_input_types k v d es b /\
     z IN lh_el k (lh_input_product k v d es b)
     ==> (!t. t IN lh_samples k v d es ==> lh_read_inputs k es z t IN lh_el k (b t)) /\
         lh_curry_inputs k v d es (lh_read_inputs k es z) = z`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_INPUT_TYPES; LH_INPUT_PRODUCT;
    LH_CURRY_INPUTS; LH_SAMPLES; LH_IN_SIGMA; IN_SING] THENL
   [REWRITE_TAC[LH_READ_INPUTS] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `i:num`; `j:num`; `(v:(num->A)->lh_term->A) d h`;
    `\x:A. lh_input_product k v (lh_push x d) t (b o lh_pair k x)`; `z:A`] LH_ETA) THEN
  ASM_REWRITE_TAC[LH_SECTION] THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `!x:A. x IN lh_el k (v d h) ==>
       (!y. y IN lh_samples k v (lh_push x d) t ==>
          lh_read_inputs k t (lh_app k z x) y IN lh_el k (b (lh_pair k x y))) /\
       lh_curry_inputs k v (lh_push x d) t (lh_read_inputs k t (lh_app k z x)) =
       lh_app k z x` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
     [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`lh_push (x:A) d`;
      `(b:A->A) o lh_pair k x`;`lh_app k z (x:A)`]) THEN ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!x y:A. x IN lh_el k (v d h) /\ y IN lh_samples k v (lh_push x d) t ==>
       lh_read_inputs k (CONS h t) z (lh_pair k x y) =
       lh_read_inputs k t (lh_app k z x) y` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LH_READ_INPUTS] THEN
    SUBGOAL_THEN `lh_unpair k (lh_pair k (x:A) y) = (x,y)`
      (fun th -> REWRITE_TAC[th]) THEN ASM_MESON_TAC[LH_INPUT_VALID];
    ALL_TAC] THEN
  CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `lh_lam k ((v:(num->A)->lh_term->A) d h) (lh_app k (z:A))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC LH_LAM_CONG THEN REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
    `lh_curry_inputs k v (lh_push x d) t (lh_read_inputs k t (lh_app k (z:A) x))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN MATCH_MP_TAC LH_CURRY_CONG THEN ASM_SIMP_TAC[o_THM]);;
