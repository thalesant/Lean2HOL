let LH_PORT_SLOT = prove
 (`!zs k:num->A->bool v d x j p.
     p IN lh_ports k v d zs j x ==>
     ?n u i es ts y. lh_branch_at k d zs x n u i es ts /\
        y IN lh_samples k v u es /\ p = lh_pair k (lh_nat k (j + n)) y`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_PORTS; NOT_IN_EMPTY]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_BRANCH_AT; LH_SLOT_CASE; LH_PORTS; IN_UNION; IN_IMAGE] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `0` THEN REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  POP_ASSUM(fun mem -> FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP mem)) THEN
  EXISTS_TAC `SUC n` THEN REWRITE_TAC[ARITH_RULE `j + SUC n = SUC j + n`] THEN
  ASM_MESON_TAC[]);;
