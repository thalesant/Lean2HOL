let LH_ROUTE_PAST = prove
 (`!k:num->A->bool w r N J G d h t v u ds ts b n l i R.
     oc_sizes k /\ lh_bounded k v l u ds /\
     lh_exposure k w r N J G d h t (lh_input_route k v u ds ts b) n /\
     (!y. y IN lh_samples k v u ds ==> (i,MAP (v (lh_extend_tuple k u y)) ts) IN R)
     ==> lh_past k w r N J G d h t (\j a. j = i /\ a = b)
          (\j xs cs js. (j,js) IN R) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_EXPOSURE_PAST THEN
  EXISTS_TAC `lh_input_route (k:num->A->bool) v u ds ts b` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`xs:A list`;`cs:A list`;`a:num`;`js:A list`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ds:lh_term list`;`k:num->A->bool`;`v:(num->A)->lh_term->A`;
    `u:num->A`;`l:num`;`ts:lh_term list`;`b:num`;`xs:A list`;`cs:A list`;`a:num`;
    `js:A list`] LH_ROUTE_SAMPLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_SIMP_TAC[]);;
