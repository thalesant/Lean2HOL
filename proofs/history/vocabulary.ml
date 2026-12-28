let LH_PRESENT_EXISTS = prove
 (`!e ks. lh_present e ks <=> !k. MEM k ks ==> ?c. MEM (lh_roleof k c) e`,
  REWRITE_TAC[LH_PRESENT; GSYM ALL_MEM; LH_ID_OF] THEN
  MESON_TAC[SELECT_AX]);;

let LH_VOCAB_APPEND = prove
 (`!e items. lh_vocab e SUBSET lh_vocab (APPEND e items)`,
  SUBGOAL_THEN `!e items ks. lh_present e ks ==> lh_present (APPEND e items) ks`
  ASSUME_TAC THENL
   [REWRITE_TAC[LH_PRESENT_EXISTS; MEM_APPEND] THEN MESON_TAC[];
    REWRITE_TAC[SUBSET; LH_VOCAB; IN_ELIM_THM; MEM_APPEND] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[]]);;

let LH_PRIM_VOCAB = prove
 (`!e. lh_prim_support e (lh_vocab e)`,
  REWRITE_TAC[LH_PRIM_SUPPORT; LH_VOCAB; IN_ELIM_THM; LH_TEXT_ROLES] THEN
  GEN_TAC THEN REPEAT CONJ_TAC THENL
   [MESON_TAC[]; MESON_TAC[];
    REWRITE_TAC[LH_PRESENT; ALL] THEN MESON_TAC[];
    DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`op:lh_role`;`lh_id_of e op`] THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_PRESENT; ALL; MEM]) THEN ASM_MESON_TAC[]]);;

let LH_ADMITTED_USE = prove
 (`!k:num->A->bool w catalog ds r cap e m s b.
   oc_sizes k /\ lh_admitted catalog r cap ds e /\
   lh_primitives_ready k w e m s b /\
   (!v. lh_agrees (lh_vocab e) w v ==>
       lh_record_cases k v e m s b /\ lh_projection_table k v e m s b /\
       lh_builds k v e m s b /\ lh_installed_peers k v e m s b /\ lh_q_domains k v e m s b)
   ==> lh_meets k w s (lh_use_req (lh_vocab e) e m b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_MEETS] THEN
  MATCH_MP_TAC LH_STABLE_OPERATIONS THEN ASM_REWRITE_TAC[LH_PUBLIC_OPERATIONS] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
     `s:num->num`;`b:num`;`lh_vocab e`] LH_PRIMITIVE_EXTENSION) THEN
  ASM_SIMP_TAC[LH_PRIM_VOCAB] THEN ASM_MESON_TAC[LH_ADMITTED_NAMES]);;
