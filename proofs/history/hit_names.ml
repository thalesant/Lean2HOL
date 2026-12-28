let LH_VISIT_OWNER = prove
 (`!e s p q d f us xs ys gs ts qs c j zs.
    MEM (lh_found (lh_nested gs ts qs) c j zs) (FST (lh_visit e s p q d f us xs ys))
    ==> MEM c (MAP lh_name gs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[MEM; FST; injectivity "lh_hit"; injectivity "lh_instance"] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_OLDER]);;

let LH_WALK_OWNER = prove
 (`!t e s p q d xs ys gs us qs c j zs.
    MEM (lh_found (lh_nested gs us qs) c j zs) (FST (lh_walk e s p q d xs ys t))
    ==> MEM c (MAP lh_name gs)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_WALK; LH_PAIR_WALK; LET_DEF; LET_END_DEF; FST; MEM_APPEND; MEM] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_VISIT_OWNER]);;

let LH_HIT_OWNER = prove
 (`!e s p q fs ps keys hits gs us qs c j zs.
    lh_discovery e s p q fs ps keys hits /\
    MEM (lh_found (lh_nested gs us qs) c j zs) hits
    ==> ?f. MEM f gs /\ c = lh_name f`,
  REWRITE_TAC[LH_DISCOVERY; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC MP_TAC) THEN DISCH_THEN(fun th ->
   DISCH_THEN(CONJUNCTS_THEN2 (fun eq -> MP_TAC(REWRITE_RULE[eq] th)) (K ALL_TAC))) THEN
  REWRITE_TAC[LH_SCAN; LH_MEM_FLAT; GSYM MEM_MAP] THEN MESON_TAC[LH_WALK_OWNER]);;
