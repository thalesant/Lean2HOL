let LH_SLOT_PORT = prove
 (`!zs k:num->A->bool v d x n u i es ts y j.
     oc_sizes k /\ lh_branch_at k d zs x n u i es ts /\
     lh_valid k y /\ y IN lh_samples k v u es
     ==> lh_pair k (lh_nat k (j + n)) y IN lh_ports k v d zs j x /\
         lh_port_target k v d zs j x (lh_pair k (lh_nat k (j + n)) y) =
         (i,MAP (v (lh_extend_tuple k u y)) ts)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_BRANCH_AT]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_BRANCH_AT; LH_SLOT_CASE; LH_PORTS; LH_PORT_TARGET; IN_UNION] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `j + SUC p = SUC j + p`] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `es:lh_term list` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[ADD_CLAUSES; LH_NUMBERED_PAIR; LH_INDEX_AT] THEN
    ASM_MESON_TAC[IN_IMAGE];
    ASM_SIMP_TAC[LH_NUMBERED_PAIR; ARITH_RULE `~(j + SUC p = j)`;
      ARITH_RULE `j + SUC p = SUC j + p`; ARITH_RULE `~(SUC j + p = j)`] THEN
    ASM_MESON_TAC[]]);;
